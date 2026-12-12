"""Exact small-field falsification tests for the two lattice arguments.
Python 3 + NumPy. All ranks and kernels are calculated over F_5 by elimination.
No floating point, probabilistic tests, or algebraic geometry are used here.
"""
import itertools as it
import numpy as np
p = 5
def eye(n):
    return np.eye(n, dtype=np.int64)
def rref(m):
    m = np.asarray(m, dtype=np.int64) % p
    piv = []
    for j in range(m.shape[1]):
        i = len(piv)
        rows = np.flatnonzero(m[i:,j])
        if not len(rows):
            continue
        k = i + rows[0]
        m[[k,i]] = m[[i,k]]
        m[i] = m[i] * pow(int(m[i,j]),-1,p) % p
        coeff = m[:,j].copy()
        coeff[i] = 0
        m = (m - coeff[:,None]*m[i]) % p
        piv.append(j)
    return m[:len(piv)], piv
def ker(m):
    a, piv = rref(m)
    n = m.shape[1]
    free = [j for j in range(n) if j not in piv]
    k = eye(n)[free,:]
    k[:,piv] = -a[:,free].T % p
    assert not np.any(m @ k.T % p)
    return k
def basis(m):
    return rref(m)[0]
def same(a,b):
    return np.array_equal(basis(a),basis(b))
def units(d):
    return eye(d*d).reshape(-1,d,d)
def lincombs(S):
    for c in it.product(range(p), repeat=len(S)):
        yield (np.array(c) @ S.reshape(len(S),-1)).reshape(S[0].shape) % p
def gram(S):
    return np.einsum('iab,jba->ij',S,S) % p
def inv(m):
    n = len(m)
    out = basis(np.hstack([m,eye(n)]))[:,n:]
    assert np.array_equal(m @ out % p, eye(n))
    return out
def perp(S):
    d = len(S[0])
    return ker(S.transpose(0,2,1).reshape(len(S),-1)).reshape(-1,d,d)
def centralizer(S):
    d = len(S[0])
    eq = np.array([[(a@b-b@a).ravel() for a in S] for b in units(d)])
    return ker(eq.reshape(d*d,-1).T).reshape(-1,d,d)
def tests(S):
    # Use the unscaled dual, which gives the same test span at good primes.
    d = len(S[0])
    G = inv(gram(S))
    # φ_i(a_j x) = row i of a_j, x is the free column.
    T = np.einsum('aj,jix,ayv->ivyx',G,S,S).reshape(-1,d,d) % p
    assert not np.any((T[:,None] @ S - S @ T[:,None]) % p)
    C = centralizer(S)
    # This equality is an extra check. The new proof only needs inclusion.
    assert same(T.reshape(-1,d*d),C.reshape(-1,d*d))
    # Use a basis of explicit tests, plus identity.
    return np.vstack([[eye(d)],basis(T.reshape(-1,d*d)).reshape(-1,d,d)])
def core(f,T,t):
    # All (x,y) satisfying c y = t f c x for every listed test.
    d = len(f)
    return ker(np.concatenate([-t*f@T,T],axis=2).reshape(-1,2*d))
def check_graph(f,T):
    K = core(f,T,1)
    assert not np.any(K[:,len(f):])
    for t in (2,3,4):
        assert same(K,core(f,T,t))
    return len(K)
def check_hyper(f,J):
    d = len(f)
    fd = inv(J) @ f.T @ J % p
    h = np.kron(np.array([[1,0,3,0],[2,0,-6,0],[0,1,0,3],[0,2,0,-6]]),eye(d))
    symp = np.kron(eye(4),J)
    assert np.array_equal(h.T @ symp @ h % p, np.kron(np.roll(eye(4),2,axis=0),J)%p)
    I = eye(d)
    Z = I*0
    tags = set()
    for t in (1,2,3,4):
        R = (h @ np.block([[I,Z],[t*f,Z],[Z,-t*fd],[Z,I]])) % p
        assert not np.any(R.T @ symp @ R % p)
        E = basis(R.T)
        assert len(E)==2*d
        tags.add(E.tobytes())
    assert len(tags)==4
    return fd
def all2():
    # Enumerate all proper unital subspaces containing I via subspaces
    # of M2/kI of dimensions 0, 1 and 2. Normalized lines and plane normals.
    base = units(2)[:3]
    yield np.array([eye(2)])
    for v in it.product(range(p),repeat=3):
        if next((x for x in v if x),0)!=1: continue
        A = np.array([v])
        for B in (A,ker(A)):
            yield np.vstack([[eye(2)],(B@base.reshape(3,-1)).reshape(-1,2,2)])
def main():
    J = np.array([[0,1],[-1,0]])
    counts = [0]*5
    checks = 0
    for S in all2():
        counts[0] += 1
        if len(basis(np.vstack([S,(S[:,None]@S).reshape(-1,2,2)]).reshape(-1,4)))!=len(S):
            continue
        counts[1]+=1
        if len(basis(gram(S))) < len(S): continue
        counts[2]+=1
        T = tests(S)
        for f in lincombs(perp(S)):
            if not np.any(f): continue
            fd = check_hyper(f,J)
            for u in [f,fd]:
                assert not np.any(np.trace(S@u,axis1=1,axis2=2)%p)
                check_graph(u,T)
                checks+=1
            counts[3]+=1
            if len(basis(f))<2: counts[4]+=1
    assert counts == [63,38,26,724,144], counts
    print("M2(F5) proper unital subspaces, subalgebras, good, (S,f), singular f:",counts)
    print("Graph checks over all four nonzero parameters (including adjoints):",checks)
    # A simple factor with multiplicity, a product with unequal blocks, and a
    # nonsplit quadratic field with multiplicity. Include a non-diagonal basis.
    Z = eye(2)*0
    A = np.array([[0,2],[1,0]])
    for S in [np.kron(units(2),eye(2)),
              np.array([np.block([[b,Z],[Z,Z]]) for b in units(2)]+[np.diag([0,0,1,1])]),
              np.array([eye(4),np.kron(A,eye(2))])]:
        J4 = np.kron(eye(2),J) if len(S)!=2 else np.kron(J,eye(2))
        # The second choice is a direct sum of a full two-dimensional
        # symplectic block and a scalar block. The last uses det pairing.
        assert not np.any([np.trace(S@u,axis1=1,axis2=2)%p for u in perp(S)])
        T = tests(S)
        sizes = set()
        for f in perp(S):
            fd = check_hyper(f,J4)
            assert not np.any(np.trace(S@fd,axis1=1,axis2=2)%p)
            for u in [f,fd]: sizes.add(check_graph(u,T))
        print("M4(F5) dimension of S, perpendicular basis tested, graph core dimensions:",
              len(S),len(perp(S)),sorted(sizes))
    # Test primitive corners independently, allowing nonzero trace components.
    S = np.kron(units(2),eye(2))
    T = centralizer(S)
    count=0
    for f0 in lincombs(units(2)):
        if np.array_equal(f0,eye(2)*f0[0,0]): continue
        for a,b in it.product(range(2),repeat=2):
            f = np.kron(units(2)[2*a+b],f0)
            expected = np.hstack([ker(np.kron(units(2)[3*b],eye(2))),np.zeros((2,4),dtype=int)])
            for t in range(1,5): assert same(core(f,T,t),expected)
            count+=1
    assert count==2480
    print("M2 acting with multiplicity two, original primitive corners tested:",count)
    # Negative controls. Each proves that the stated weakened test would fail.
    D = np.array([np.diag([1,0]),np.diag([0,1])])
    F = np.array([[1,1],[0,0]])
    assert not same(core(F,tests(D),1),core(F,tests(D),2))
    N = np.array([[0,1],[0,0]])
    bad = np.array([eye(2),N])
    assert len(basis(gram(bad)))<2 and not np.any(np.trace(N@bad,axis1=1,axis2=2)%p)
    assert not same(core(N,centralizer(bad),1),core(N,centralizer(bad),2))
    assert not same(core(N,np.array([eye(2)]),1),core(N,np.array([eye(2)]),2))
    assert np.array_equal((-eye(2))%2,eye(2)) and not np.array_equal(-eye(2),eye(2))
    print("Detected all four controls: arbitrary outsider, bad discriminant, identity-only test, level 2.")
if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions must be enabled")
    main()
