import Std

namespace FermatSymmetricConicJets

private structure Jet where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int

/-- The power-sum recurrence truncated after degree five. -/
private def step (b : Int) (a c : Jet) : Jet where
  c0 := c.c0 - a.c0
  c1 := c.c1 - a.c1 + c.c0 - a.c0
  c2 := c.c2 - a.c2 + c.c1 - a.c1 - b*a.c0
  c3 := c.c3 - a.c3 + c.c2 - a.c2 - b*a.c1
  c4 := c.c4 - a.c4 + c.c3 - a.c3 - b*a.c2
  c5 := c.c5 - a.c5 + c.c4 - a.c4 - b*a.c3

private def pair (b : Int) : Nat → Jet × Jet
  | 0 => (⟨2,0,0,0,0,0⟩, ⟨1,1,0,0,0,0⟩)
  | n+1 => let (a,c) := pair b n
           (c, step b a c)

private def coeffs (n : Nat) (b : Int) := (pair b n).1

/-- Integer interpolation data for the power n=6k+5 at b=(n+1)/6.
The coefficient degree bound in k is seven through U^5. -/
def exceptionalSamples : Bool := (List.range 8).all fun k =>
  let n := 6*k+5
  let z : Int := n
  let c := coeffs n ((k:Int)+1)
  c.c0 == 1 && c.c1 == 0 && c.c2 == 0 && c.c3 == 0 && c.c4 == 0 &&
    3240*c.c5 == z*(2*z-1)*(z-2)*(z+1)*(z-1)

/-- The two generic contacts have degree at most two in k and one in b. -/
def genericSamples : Bool := (List.range 3).all fun k =>
  ([0,1] : List Int).all fun b =>
    let n := 6*k+5
    let z : Int := n
    let a := coeffs n b
    let m := 6*k+1
    let c := coeffs m b
    a.c0 == 1 && a.c1 == 0 && a.c2 == z*(b-((k:Int)+1)) &&
      c.c0 == 1 && c.c1 == (m:Int)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem interpolation_samples : exceptionalSamples = true ∧ genericSamples = true := by
  decide

#print axioms interpolation_samples
end FermatSymmetricConicJets
