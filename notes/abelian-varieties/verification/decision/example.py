"""A finite image example for the stopping rule, using the Kummer table
proved in the note. No calculation of transcendental numbers."""
from itertools import product
def image(m):
    assert m>=8 and m&(m-1)==0
    return {(u,b,c) for u in range(1,m,2) for b in range(m) for c in range(m)
            if b%2==int(u%8 in (3,5))}
def reduce_table(t,m):
    return {tuple(x%m for x in a) for a in t}
def layer(t,n):
    d=2**n
    return {((u-1)//d,b//d,c//d) for u,b,c in t
            if (u-1)%d==b%d==c%d==0}
def compose(a,b,m):
    u,x,y=a
    v,z,w=b
    return u*v%m,(x+u*z)%m,(y+u*w)%m
def check():
    pre=None
    for n in range(2,6):
        m=2**(n+1)
        t=image(m)
        if pre is not None:assert reduce_table(t,m//2)==pre
        pre=t
        # Check membership under multiplication by a generating list.
        generators=[(3,1,0),(m-1,0,0),(1,2,0),(1,0,1)]
        seen={(1,0,0)}
        todo=list(seen)
        while todo:
            x=todo.pop()
            for g in generators:
                y=compose(g,x,m)
                if y not in seen:
                    seen.add(y);todo.append(y)
        assert seen==t
        digits=layer(t,n)
        want=set(product([0] if n==2 else [0,1],[0,1],[0,1]))
        assert digits==want
        print(f"n={n}, modulus={m}, order={len(t)}, layer dimension={len(digits).bit_length()-1}")
    print("First full dyadic layer at n=3. All finite image tests passed.")
if __name__=="__main__":check()
