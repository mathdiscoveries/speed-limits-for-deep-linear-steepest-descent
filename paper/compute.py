"""Arrival times of three aligned solutions for two layers.

The target has the singular values 2 and 1. The starts are eps times the
weights X of the paper, whose product is proportional to the target. For
weights of this form the flow is a system for four numbers. The program
integrates it for three pairs of exponents and divides the first time at which
the product is close to the target by the speed limit.
"""

from ouropen_emit import Emitter

SING = (2.0, 1.0)
EPS, DELTA = 1e-3, 1e-2


def direction(grad, p):
    """Return the maximiser of <grad, x> over the unit ball of l^p."""
    top = max(abs(g) for g in grad)
    move = [(abs(g) / top)**(1 / (p - 1)) for g in grad]
    size = sum(x**p for x in move)**(1 / p)
    return [(x if g > 0 else -x) / size for x, g in zip(move, grad)]


def velocity(w, p):
    """Return the steepest direction in each of the two layers."""
    gap = [s - a * b for s, a, b in zip(SING, *w)]
    return [direction([g * x for g, x in zip(gap, w[1 - k])], p[k])
            for k in (0, 1)]


def shifted(w, v, h):
    return [[a + h * b for a, b in zip(x, y)] for x, y in zip(w, v)]


def ratio(p, step):
    """Return the arrival time divided by the speed limit."""
    total = sum(1 / x for x in p)
    size = sum(s**(1 / total) for s in SING)
    share = [s**(1 / total) / size for s in SING]
    w = [[EPS * a**(1 / x) for a in share] for x in p]
    goal = DELTA * sum(s * s for s in SING)**0.5
    time = 0.0
    while sum((s - a * b)**2 for s, a, b in zip(SING, *w))**0.5 > goal:
        half = shifted(w, velocity(w, p), step / 2)
        w = shifted(w, velocity(half, p), step)
        time += step
    return time / size**(total / 2)


out = Emitter()
PAIRS = {'half': (3, 6), 'large': (2, 4), 'small': (6, 12)}
value = {k: ratio(p, 1e-4) for k, p in PAIRS.items()}
coarse = {k: ratio(p, 2e-4) for k, p in PAIRS.items()}
out.check('step size does not matter',
          max(abs(value[k] - coarse[k]) for k in PAIRS) < 4e-4)
out.check('sum one half stays below the limit', value['half'] < 1)
out.check('the other two sums exceed it',
          min(value['large'], value['small']) > 1.01)
for key, number in value.items():
    out.emit(f'ratio{key}', number, fmt='.3f')
out.save()
