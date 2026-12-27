#!/usr/bin/env python3
"""Write down what Z3 prints for the terms in `terms.txt`. It needs Z3's own Python module.

usage: record.py < terms.txt > printed.txt
"""

import sys

SETUP = """
p, q, r = Bools("p q r")
x, y, z = BitVecs("x y z", 16)
b = BitVec("b", 8)
A = DeclareSort("A")
u, v = Consts("u v", A)
f = Function("f", A, A)
g = Function("g", BitVecSort(16), BoolSort(), BitVecSort(16))
m = Array("m", BitVecSort(16), BitVecSort(8))
"""

if __name__ == "__main__":
    import z3

    names = dict(vars(z3))
    exec(SETUP, names)
    for line in sys.stdin:
        print(f"{line.strip()}\n    {str(eval(line, names)).replace(chr(10), chr(10) + '    ')}")
