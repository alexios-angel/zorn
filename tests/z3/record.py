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
i, j, k = Ints("i j k")
c, d = Reals("c d")
h = Function("h", IntSort(), IntSort())
w = Function("w", IntSort(), RealSort(), BoolSort())
n = Array("n", IntSort(), IntSort())
s, t, o = FPs("s t o", Float32())
e = FP("e", Float64())
rm = Const("rm", RNE().sort())
special = [0.0, -0.0, float("inf"), float("-inf")]
List = Datatype("List")
List.declare("cons", ("car", IntSort()), ("cdr", List))
List.declare("nil")
List = List.create()
l = Const("l", List)
Color, (red, green, blue) = EnumSort("Color", ["red", "green", "blue"])
Pair, pair, (fst, snd) = TupleSort("Pair", [IntSort(), BitVecSort(16)])
Tree, Wood = Datatype("Tree"), Datatype("Wood")
Tree.declare("leaf", ("val", IntSort()))
Tree.declare("node", ("kids", Wood))
Wood.declare("nil")
Wood.declare("grow", ("one", Tree), ("rest", Wood))
Tree, Wood = CreateDatatypes(Tree, Wood)
fv = [FPVal(value, Float32()) for value in [1.5, -20.0, 1e-40, 0.1, 1e30, *special, float("nan")]]
"""

if __name__ == "__main__":
    import z3

    names = dict(vars(z3))
    exec(SETUP, names)
    for line in sys.stdin:
        print(f"{line.strip()}\n    {str(eval(line, names)).replace(chr(10), chr(10) + '    ')}")
