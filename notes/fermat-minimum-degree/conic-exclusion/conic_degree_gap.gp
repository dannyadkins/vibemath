\\ Exact and 29-adic degree checks for five conics from the local theorem.
q = x^2-x+1; u = x+y-1; h = x^29+y^29-1;
conics = [q+u^2+29, q+(1-x)*u+u^2+29, 6*q+6*(1-x)*u+u^2+29, 4*y+x^2, 6*q+6*(1-x)*u+u^2];
expected_local = [[2,56], [4,54], [10,48], [58], [2,2,6,48]];
expected_global = [[58], [58], [58], [58], [2,2,54]];
degrees(fs) = vecsort(concat(vector(matsize(fs)[1], j, vector(fs[j,2], k, poldegree(fs[j,1])))));
{
  for(i=1,#conics,
    r = polresultant(conics[i], h, y);
    local_degrees = degrees(factorpadic(r,29,6));
    global_degrees = degrees(factor(r));
    if(local_degrees != expected_local[i] || global_degrees != expected_global[i], error("unexpected degrees"));
    print(i,"  local ",local_degrees,"  global ",global_degrees);
  )
}
