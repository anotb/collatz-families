"""Independent checks of the packed integers by ordinary Collatz steps."""
from itertools import product
import random
from family import GATES, observe, translate, truth


def gates():
    for label, (r,w) in GATES.items():
        for bit in ([0] if label=='|' else [0,1]):
            yes = label=='*' or label=='+' and bit==1 or label=='-' and bit==0
            for i in [0,2,6]:
                expected = (0 if i==2 else 6) if label=='|' else (2 if i==0 and yes else i)
                x = r+bit+i
                odds = 0
                for _ in range(36):
                    if x&1:
                        x = 3*x+1
                        odds += 1
                    else:
                        x //= 2
                assert x==w+expected and odds==13


def verify(rows, sample=None, extra=None):
    f = translate(rows,extra)
    d = len(rows[0])
    M = f.size
    t = 510*M+1
    e = f.bits-500*M
    W = f.increments()
    for i,x in enumerate(W):
        assert x>sum(W[:i])
        if i:
            assert x*3**13==W[i-1]*2**23
    seen = set()
    total = initial = successes = 0
    for u in range(1<<d) if sample is None else sample:
        x = f.start(u)
        assert x.bit_length()==f.bits
        assert (x+1)%(1<<(237*M))==0 and x % 3**(40*M)==3
        first, read = observe(x, 2*f.bits+e//2,t)
        assert read==int(truth(rows,u)), (rows,u,read)
        if extra is None:
            z = x
            for _ in range(f.bits):
                z = 3*z+1 if z%2 else z//2
            assert z%2==read
            check_lifts(f,u,bool(read))
            seen.add(x% (1 << (399*M)))
            total += z
            initial += x
            successes += int(truth(rows,u))
            if read:
                assert x << (225*M+1) < z
            else:
                assert z << (225*M+1) < x
        if truth(rows,u):
            assert first is None
        else:
            assert first==250*M+(3**(250*M)).bit_length()
            assert first<=649*M
    if extra is None:
        assert len(seen) == (1<<d if sample is None else len(sample))
        unit = 3**(445*M-1) << (445*M-2)
        assert total // unit == successes
        assert 0 <= total % unit <= (unit >> (8*M-d))
        if successes:
            assert initial << (224*M) < total
        else:
            assert total << (225*M+1) < initial
    return f.dilation


def check_lifts(f, u, ok):
    k = 399*f.size
    mod = 1 << k
    b = f.start(u) % mod
    # Recalculate the prefix slope directly, independently of the formula.
    z = b
    pow3 = 1
    passed = True
    for j in range(1,k+1):
        if z&1:
            z = 3*z+1
            pow3 *= 3
        z //= 2
        if pow3 < 1<<j:
            passed = False
            break
    assert passed == ok
    for a in (1, 31):
        x = b+a*mod
        first, _ = observe(x,1000*f.size,1)
        if ok:
            assert first is None
        else:
            assert first is not None and first <= 649*f.size


def examples():
    rows = ["++", "--"]
    f = translate(rows)
    assert f.bits == 5401
    acc = 0
    for u in range(4):
        x = f.start(u)
        first, parity = observe(x,12000,f.bits)
        z = x
        for _ in range(f.bits):
            z = 3*z+1 if z&1 else z//2
        acc += z
        actual = first,parity,z.bit_length()
        assert actual == ((None,1,6899) if u in (1,2) else (3878,0,3877))
    assert acc // (3**2669 << 2668) == 2
    for x,e,y in [(10424999137431,45,1),(6213783,22,5),(1113510039,29,7)]:
        assert x%24==15 and observe(x,6+e,6)[0]==8
        z = x
        for j in range(6+e):
            z = 3*z+1 if z&1 else z//2
            if j==5:
                assert z == (y << e)
        assert z==y
    # The extra point of Section 5 passes even for an inconsistent system.
    f = translate(["+.", "-."])
    assert all(not truth(["+.","-."],u) for u in range(4))
    x = f.base + 2*f.increments()[0]
    assert f.start(1)<x<f.start(2)
    assert observe(x,2*f.bits,f.bits)==(None,1)
    print("PASS page 1, the extra point, and the three destinations")


def sums():
    def at(x,t):
        for _ in range(t):
            x = 3*x+1 if x&1 else x//2
        return x

    for m in range(12):
        size=1<<m
        for a,d in [(1,1),(35,3),(101,23)]:
            delta=sum(at(a+d*i+size,m)-at(a+d*i,m) for i in range(size))
            assert 7*delta == 10*4**m-3*(-3)**m
    paths=[[at(x,j) for j in range(42)] for x in range(36208,36224)]
    assert all(a.index(1)==41 and a[33]==256 for a in paths)
    assert len({a[32] for a in paths})>1
    assert max(paths[-1])==1237840
    assert [next(j for j,t in enumerate(s) if t<s[0]) for s in (paths[0],paths[-1])] == [1,21]
    assert [paths[i+8][3]-paths[i][3] for i in range(8)]==[1,6,6,36,6,6,6,36]

    for rules in (["++","--"],["+.","-."],["+..","-..","..+"],["*.","**"]):
        f=translate(rules)
        m=f.bits
        n=f.size
        a=6**(250*n)
        b=6**(445*n-1)
        for v in (0,3,31):
            D=0
            for u in range(1<<f.d):
                x=f.start(u)+(v<<m)
                D+=at(x+(1<<m),m)-at(x,m)
            count=sum(truth(rules,u) for u in range(1<<f.d))
            assert D== (a<<f.d)+count*(b-a)
    print("PASS the two sum identities and the sixteen starts on page 10")


def check():
    if not __debug__:
        raise RuntimeError('run without -O')
    gates()
    examples()
    sums()
    rng = random.Random(314159)
    alph = ".+-*"
    tested = 0
    scales = {}
    for d,c in [(1,1),(1,2),(2,1),(2,2)]:
        for chars in product(alph,repeat=d*c):
            rows = [''.join(chars[i:i+d]) for i in range(0,d*c,d)]
            D = verify(rows)
            assert scales.setdefault((d,c),D)==D
            tested+=1<<d
    print(tested,"starts from all signed rectangles through 2 by 2")
    before=tested
    for labels in product([False,True], repeat=4):
        f = ['**' if same else ''.join('-' if u>>i&1 else '+' for i in range(2))
             for u,same in enumerate(labels)]
        assert tuple(truth(f,u) for u in range(4))==labels
        assert scales.setdefault((2,4),translate(f).dilation)==verify(f)
        tested+=4
    print(tested-before, "starts from all 16 two-variable truth tables")
    before=tested
    for d,c in [(3,4),(5,2),(7,3),(9,5)]:
        for e in (0,None,71):
            rows = [''.join(rng.choice(alph) for _ in range(d)) for _ in range(c)]
            verify(rows,rng.sample(range(1<<d),4),e)
            tested+=4
    print(tested-before,"starts from larger rectangles and other deadlines")
    print("PASS",tested,"starts and all 27 gate cases")


if __name__=='__main__':
    check()
