"""Independent nullity check by propagating a basis of first rows."""
if not __debug__:raise RuntimeError("Assertions required")
def nullity(n):
    piv={}
    mask=(1<<n)-1
    for j in range(n):
        last,x=0,1<<j
        for r in range(n):
            last,x=x,last^x^(x>>1)^((x<<1)&mask)
        while x:
            p=x.bit_length()
            if p not in piv:
                piv[p]=x
                break
            x^=piv[p]
    return n-len(piv)
for n,target in [(56,0),(170,36),(3248,36)]:
    d=nullity(n)
    print(n,d,flush=True)
    assert d==target
