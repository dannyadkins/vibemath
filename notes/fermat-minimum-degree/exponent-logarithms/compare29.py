"""Check equality of the two constraint spaces for every cyclic factor."""
import independent29 as alt
import certificate as main

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    direct = alt.constraints()
    scaled = main.matrix(29, 23)
    for i in range(27):
        pair = direct[3*i:3*i+3]
        for v in scaled[3*i:3*i+3]:
            row = list(map(int, v[:41]))
            factor = alt.U
            for k in range(11):
                factor = alt.mul(factor, (1, -1))
                val = alt.mul(factor, tuple(map(int, v[41+2*k:43+2*k])))
                row.extend([alt.trace(val), alt.trace(alt.mul(val, alt.W))])
            pair.append(row)
        assert main.nmod_mat(pair[:3], 29).rank() == main.nmod_mat(pair[3:], 29).rank()
        assert main.nmod_mat(pair, 29).rank() == main.nmod_mat(pair[:3], 29).rank()
    print("All 27 constraint spaces coincide after the parameter change.")
