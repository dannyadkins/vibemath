import Mathlib.Data.Nat.Basic

namespace FermatSeventeen

-- Pole-free adjunction indices (i,j,17-i-j) invariant under weights (-3,1,0).
def triples : List (Nat × Nat × Nat) := Id.run do
  let mut result := []
  for i in List.range 17 do
    for j in List.range 17 do
      if i > 0 && j > 0 && i+j < 17 && j % 17 == 3*i % 17 then
        result := result ++ [(i,j,17-i-j)]
  return result

def reorder (v : Nat × Nat × Nat) : List (Nat × Nat × Nat) :=
  let (i,j,k) := v
  [(i,j,k),(i,k,j),(j,i,k),(j,k,i),(k,i,j),(k,j,i)]

/-- Tangent evaluations mod 2 for a double cusp, two distinct cusps,
and the conjugate pair in the field of four elements. -/
def bit (kind delta i j : Nat) : Nat :=
  if kind == 2 then
    -- Trace of alpha^(delta+i-1+2*(j-17)); -35 is 1 modulo 3.
    if (delta + i + 2*j + 1) % 3 == 0 then 0 else 1
  else
    let a := delta % 2
    let b := delta / 2
    ((if i == 1 then a else 0) +
      (if kind == 0 then (if i == 2 then b else 0)
       else (if j == 1 then b else 0))) % 2

def imageVector (kind delta perm : Nat) : List Nat :=
  triples.map fun v =>
    let (i,j,_) := (reorder v)[perm]!
    bit kind delta i j

def separates (kind delta : Nat) : Bool := Id.run do
  let vectors := (List.range 6).map (imageVector kind delta)
  let used := vectors.filter (fun v => v.any (fun b => b == 1))
  return used.any fun v => used.any (fun w => v != w)

set_option maxRecDepth 10000 in
theorem all_quadratic_directions :
    triples.length = 8 ∧
    ([0,1].all fun k => [1,2,3].all (separates k)) = true ∧
    ([0,1,2].all (separates 2)) = true := by decide +kernel

#print axioms all_quadratic_directions
end FermatSeventeen
