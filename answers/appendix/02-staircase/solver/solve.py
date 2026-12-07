"""Generate a complete staircase-rectangle evacuation sequence.

Generation uses only the Python standard library.
Optional --verify requires NumPy and performs sampled path validation.
"""
import argparse
import json
from pathlib import Path

from core import make
from medium import construct as two_turn


def construct(n):
    if n < 3:
        raise ValueError('n must be an integer at least 3')
    if n >= 43 or (n >= 34 and n % 2 == 0):
        result = make(n)
        result['variant'] = 'four-stage-linear'
    else:
        result = two_turn(n)
        result['variant'] = 'two-turn-small' if n >= 12 else 'small-fallback'
    result['step_count'] = len(result['operations'])
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    data = construct(args.n)
    if args.verify:
        from verify import verify
        data['sample_checks'] = verify(data)
    path = args.output or Path(__file__).parent / f'linear-n{args.n}.json'
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding='utf-8')
    print(json.dumps({'n': args.n, 'steps': data['step_count'],
                      'variant': data['variant'], 'output': str(path)},
                     ensure_ascii=False))
