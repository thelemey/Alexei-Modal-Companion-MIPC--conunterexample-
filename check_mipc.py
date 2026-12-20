#!/usr/bin/env python3
"""Проверка E и контроценки F в алгебре из записки. Python 3.9+, без пакетов.

Конечные слои сканируются от верхнего вниз. Для каждого подвыражения
помним, у каких импликаций уже был контрпример в c_j, и у каких всеобщих
кванторов он был где угодно. Для атомов сохраняем пересечение оценок
в c_j. Это точное состояние, достаточное для следующего шага.
Программа не проверяет вывод в MS4 и доказательство замкнутости алгебры.
"""
from collections import defaultdict, deque
from itertools import product
from functools import lru_cache

# Выражения записаны в порядке построения, одинаковые части имеют один номер.
ops = []
@lru_cache(None)
def node(op, left=0, right=0):
    ops.append((op, left, right))
    return len(ops)-1

def meet(x, y): return node('&', x, y)
def join(x, y): return node('|', x, y)
def imp(x, y): return node('>', x, y)
def allq(x): return node('!', x)
def ex(x): return node('?', x)
def both(*xs):
    out = xs[0]
    for x in xs[1:]:
        out = meet(out, x)
    return out

u,v,b,s,t = [node('var', i) for i in range(5)]
A, S = meet(u,v), allq(s)
def guard(q):
    return meet(allq(imp(imp(S,q),q)), allq(imp(allq(join(q,S)),S)))
H = both(ex(b), allq(meet(join(u,v),imp(imp(A,b),A))), guard(u), guard(v))
D = allq(meet(join(u,imp(A,t)),join(v,imp(meet(A,t),b))))
J = allq(join(v,D))
G = allq(meet(imp(meet(J,imp(D,b)),t),imp(meet(t,imp(b,D)),J)))
E, F = imp(meet(H,G),S), imp(H,S)
FULL = (1<<5)-1
initial = (FULL, 0)
regular = (0b011,0b010,0b100)   # r, a, c. Маска конуса внутри слоя
limit = (0b0101,0b0110,0b0100,0b1000)  # r+, r-, a, c
bottom = (1,2,4)                 # x+, x-, x0
def check(ok, *data):
    if not ok:
        raise AssertionError(data)

@lru_cache(None)
def masks(cones):
    # Для множества нарушителей возвращаем все точки, откуда их не видно.
    return tuple(sum(1<<j for j,c in enumerate(cones) if not (c & bad))
                 for bad in range(1<<len(cones)))

def scan(labels, cones, past):
    # past[k] содержит биты точек, откуда виден контрпример к k
    # на строго более высоком слое. У ! это все точки или ни одной.
    full = (1 << len(cones))-1
    safe = masks(cones)
    val = [sum(1<<j for j,a in enumerate(labels) if (a>>i)&1)
           for i in range(5)]
    for k in range(5,len(ops)):
        op, l, r = ops[k]
        if op == '&': z = val[l] & val[r]
        elif op == '|': z = val[l] | val[r]
        elif op == '>': z = safe[val[l] & ~val[r]] & ~past[k]
        elif op == '!': z = full if val[l] == full and not past[k] else 0
        elif op == '?': z = full if val[l] else 0
        else: raise ValueError(op)
        val.append(z)
    return val

def uniform_past(state, full):
    return tuple(full if state[1] >> i & 1 else 0 for i in range(len(ops)))

def advance(state, c, val):
    # c видит все c_j предыдущих слоёв. Квантор ! уже учитывает всю историю.
    failed = sum(1<<k for k,(op,_,_) in enumerate(ops)
                 if op in ('>','!') and not val[k] & 4)
    check((state[1] & ~failed)==0, "нарушена монотонность сводки")
    return state[0] & c, failed

def bottom_past(val):
    # Из x+, x-, x0 видны соответственно r+, r-, c предельного слоя.
    # Их значения импликаций уже учитывают все доступные выше точки.
    return tuple((~z & 3) | ((~z >> 1)&4) for z in val)

@lru_cache(None)
def subsets(a):
    return tuple(i for i in range(32) if not i & ~a)

def verify():
    # Для опровержения E нужно H и G в точке с ложным S. Обе предпосылки
    # сохраняются на всех более высоких слоях и постоянны внутри слоя.
    queue = deque([initial])
    visited = {initial}
    nreg = nlim = nbot = 0
    while queue:
        state = queue.popleft()
        past = uniform_past(state,7)
        loops = defaultdict(list)
        for a,c in product(subsets(state[0]),repeat=2):
            for r in subsets(a):
                labels = (r,a,c)
                z = scan(labels,regular,past)
                nreg += 1
                check(z[E]==7, "конечный слой",state,labels)
                if z[H]!=7 or z[G]!=7: continue
                new = advance(state,c,z)
                if new not in visited:
                    queue.append(new)
                    visited.add(new)
                if new==state: loops[a,c].append(r)

        # Состояние меняется только добавлением битов нарушений и потерей
        # атомов. На бесконечном хвосте оно постоянно. Там a,c постоянны,
        # а r имеет два предельных значения, возможно совпадающих.
        for (a,c),rs in loops.items():
            for rp,rm in product(rs,repeat=2):
                lab = (rp,rm,a,c)
                z = scan(lab,limit,uniform_past(state,15))
                nlim += 1
                check(z[E]==15, "предельный слой",state,lab)
                if z[H]!=15 or z[G]!=15: continue
                history = bottom_past(z)
                for root in product(subsets(rp),subsets(rm),subsets(c)):
                    nbot += 1
                    wv = scan(root,bottom,history)
                    check(wv[E]==7, "нижний слой",state,lab,root)
    check(nreg and nlim and nbot, "пустой перебор")
    print("Состояний",len(visited),"| конечные слои",nreg,
          "| предельные слои",nlim,"| нижние слои",nbot)
    print("В проверенных случаях опровержений E нет.")

def countervaluation():
    # Контроценка F. Значение t несущественно. Сначала чётный, затем нечётный слой.
    plus = (1<<v) | (1<<s)
    minus = (1<<u) | (1<<s)
    a, c = plus | minus, plus | minus | (1<<b)
    state = initial
    seen = set()
    for _ in range(2*len(ops)+15):
        if state in seen: break
        seen.add(state)
        for r in (plus, minus):
            z = scan((r,a,c),regular,uniform_past(state,7))
            check(z[H]==z[S]==7,"контроценка на конечных слоях")
            state = advance(state,c,z)
    else: raise AssertionError("нет стабилизации")
    z = scan((plus,minus,a,c),limit,uniform_past(state,15))
    check(z[H]==z[S]==15,"контроценка на предельном слое")
    root = tuple(label & ~(1<<s) for label in (plus,minus,c))
    z = scan(root,bottom,bottom_past(z))
    check(z[H]==7 and z[S]==z[F]==0 and z[E]==7,"контроценка внизу")
    print("На нижнем слое H истинна, S и F ложны во всех трёх точках.")

if __name__ == '__main__':
    countervaluation()
    verify()
