"""Translate a fixed pattern so that the Collatz map evaluates a CNF.

A row has one character per Boolean variable, in index order. A dot
means absent, + positive, - negative, * true. The list of rows is AND.
Assignment bit 0 is the least significant bit. Python 3.11 or newer.
"""

from dataclasses import dataclass

# Input and output anchors for each instruction.
GATES = {
    ".": (815484, 154991),
    "+": (254203, 48314),
    "-": (7257032, 1379261),
    "*": (75964, 14438),
    "|": (3777, 722),
}


@dataclass(frozen=True)
class Family:
    d: int
    rows: int
    bits: int
    base: int
    dilation: int

    @property
    def size(self):
        return (self.d + 1)*self.rows

    def increments(self):
        return tuple(self.dilation * (1 << (23*i)) * 3**(13*(self.d-1-i))
                     for i in range(self.d))

    def start(self, assignment):
        if not 0 <= assignment < 1 << self.d:
            raise ValueError("assignment does not fit")
        return self.base + sum(x for i,x in enumerate(self.increments())
                               if assignment >> i & 1)


def translate(rows, extra=None):
    """The same d, row count and padding give the same dilation for any rows.

    At the default width the parity at one ordinary step per bit gives
    the truth value. The first-descent test works for every padding.
    """
    if not rows or not rows[0]:
        raise ValueError("use at least one row and one variable")
    d = len(rows[0])
    if any(len(row)!=d or set(row)-set(".+-*") for row in rows):
        raise ValueError("expected a nonempty rectangle of . + - *")
    size = len(rows)*(d+1)
    if extra is None:
        extra = 400*size+1
    if extra < 0:
        raise ValueError("padding cannot be negative")
    m = 500*size+extra
    n = 399*size+extra
    rise = 237*size
    Q = 1 << n
    H = 3**(40*size)
    # A congruence is all that remains of each packed anchor.
    factor = (pow(3, -13, Q) << 23) % Q
    v = -6
    for row in reversed(rows):
        for symbol in reversed(row+'|'):
            r,w = GATES[symbol]
            v = (r + factor*(v-w)) % Q
    initial = pow(3,-rise,Q) << rise
    residue = (initial * (v+1)-1) % Q
    # The occurrence of a variable has coefficient 1 in every instruction.
    period = pow(factor,d+1,Q)
    coefficient = 0
    for _ in rows:
        coefficient = (1 + period*coefficient) % Q
    scale = initial * coefficient * pow(3,-13*(d-1),Q) % Q
    # Put all starts in one ternary residue class as in Section 7.
    inverse = pow(Q,-1,H)
    dilation = scale + Q*((-scale*inverse) % H) + Q*H
    lead = 1 << (m-1)
    base = lead + residue + Q*(((3-lead-residue)*inverse) % H)
    return Family(d,len(rows),m,base,dilation)


def truth(rows, assignment):
    return all(any(p=='*' or p=='+' and assignment>>i&1 or
                   p=='-' and not assignment>>i&1
                   for i,p in enumerate(row)) for row in rows)


def observe(x, limit, date):
    """Ordinary Collatz iteration. No subdivision into gates or shortcuts."""
    if not (0 < date <= limit):
        raise ValueError("the observation must be inside the time window")
    z = x
    drop = None
    snapshot = None
    for t in range(1,limit+1):
        z = 3*z+1 if z&1 else z//2
        if z < x and drop is None:
            drop = t
        if t==date:
            snapshot = z&1
        if drop is not None and snapshot is not None:
            break
    return drop,snapshot


if __name__=='__main__':
    # (a OR b) AND (NOT a OR NOT b)
    example = ["++", "--"]
    box = translate(example)
    print("bits",box.bits)
    print("a b   parity   first drop")
    total = 0
    for u in range(4):
        z = box.start(u)
        drop,snapshot = observe(z,2000*box.size,box.bits)
        print(u&1,u>>1,"    ",snapshot,"    ",drop or f"> {2000*box.size:,}")
        for _ in range(box.bits):
            z = 3*z+1 if z&1 else z//2
        total += z
    unit = 3**(445*box.size-1) << (445*box.size-2)
    print("count from the sum",total//unit)
