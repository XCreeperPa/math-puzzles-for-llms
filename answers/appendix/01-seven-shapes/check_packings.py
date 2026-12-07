from fractions import Fraction
from itertools import combinations
from pathlib import Path
from xml.etree import ElementTree

F = Fraction


def vector(p, q):
    return q[0] - p[0], q[1] - p[1]


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1]


def cross(u, v):
    return u[0] * v[1] - u[1] * v[0]


def edges(polygon):
    return list(zip(polygon, polygon[1:] + polygon[:1]))


def figures(path):
    root = ElementTree.parse(path).getroot()
    drawing = next(g for g in root if 'scale(1 -1)' in g.get('transform', ''))
    data = {}
    for label, element in zip('ABCDEFG', drawing, strict=True):
        tag = element.tag.split('}')[-1]
        if tag == 'rect':
            x, y, w, h = (F(element.get(k, '0')) for k in ('x', 'y', 'width', 'height'))
            data[label] = [(x,y),(x+w,y),(x+w,y+h),(x,y+h)]
        elif tag == 'polygon':
            data[label] = [tuple(map(F,p.split(','))) for p in element.get('points').split()]
        elif tag == 'circle' and label == 'E':
            x,y,r = (F(element.get(k)) for k in ('cx','cy','r'))
            data[label] = ((x,y),r)
        else:
            raise ValueError((label,tag))
    return data


def polygon_separated(polygon, other):
    for p, q in edges(polygon) + edges(other):
        u = vector(p, q)
        a = [cross(u, x) for x in polygon]
        b = [cross(u, x) for x in other]
        if max(a) <= min(b) or max(b) <= min(a):
            return True
    return False


def disk_separated(polygon, disk):
    centre, r = disk
    sides = [cross(vector(p,q), vector(p, centre)) for p,q in edges(polygon)]
    if min(sides) >= 0 or max(sides) <= 0:
        return False
    for p,q in edges(polygon):
        side = vector(p,q)
        delta = vector(p,centre)
        t = max(F(0),min(F(1),dot(side,delta)/dot(side,side)))
        gap = delta[0]-t*side[0], delta[1]-t*side[1]
        if dot(gap,gap) < r*r:
            return False
    return True


def verify(path):
    data = figures(path)
    centre, r = data['E']
    assert r == 2 and all(r <= c <= 9-r for c in centre)
    dimensions = {'A':[25]*4,'B':[4]*4, 'C':[4,4,25,25],
                  'D':[4,9,25,36], 'F':[9,16,25], 'G':[9,16,25]}
    for name, sizes in dimensions.items():
        polygon = data[name]
        assert all(0 <= x <= 9 for p in polygon for x in p), name
        sides = [vector(p,q) for p,q in edges(polygon)]
        assert sorted(dot(v,v) for v in sides) == sizes, name
        consecutive = list(zip(sides, sides[1:] + sides[:1]))
        turns = [cross(u, v) for u, v in consecutive]
        assert min(turns) > 0 or max(turns) < 0, name
        if name in ('A','B','C'):
            assert all(dot(u,v)==0 for u,v in consecutive), name
        elif name == 'D':
            bases = [v for v in sides if dot(v,v) in (4,36)]
            height = next(v for v in sides if dot(v,v)==9)
            assert cross(*bases)==0 and dot(bases[0],height)==0
    for p,q in combinations(data,2):
        if p=='E':
            ok = disk_separated(data[q],data[p])
        elif q=='E':
            ok = disk_separated(data[p],data[q])
        else:
            ok = polygon_separated(data[p],data[q])
        assert ok, (p,q)
    print(f'{path.name}: dimensions, containment and all 21 pairs verified exactly')


if __name__ == '__main__':
    for filename in ('zhao-shuang.svg','slope-packing.svg'):
        verify(Path(__file__).with_name(filename))
