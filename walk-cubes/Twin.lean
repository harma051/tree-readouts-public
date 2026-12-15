import Std

/- A scaled intertwining map for the two rooted limbs.
   Letters a through k stand for vertices 0 through 10. -/
namespace Twin
set_option maxHeartbeats 4000000

@[ext] structure V where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
  h : Int
  i : Int
  j : Int
  k : Int
  deriving DecidableEq

def scale (x : V) : V :=
  ⟨7*x.a, 7*x.b, 7*x.c, 7*x.d, 7*x.e, 7*x.f, 7*x.g, 7*x.h, 7*x.i, 7*x.j, 7*x.k⟩

def one : V := ⟨1,1,1,1,1,1,1,1,1,1,1⟩
def atA : V := ⟨1,0,0,0,0,0,0,0,0,0,0⟩
def atH : V := ⟨0,0,0,0,0,0,0,1,0,0,0⟩

def M (x : V) : V :=
  ⟨7*x.h,
   2*x.b - 1*x.c + 2*x.d - 2*x.e - 3*x.f + 4*x.g + 3*x.i + 1*x.j + 1*x.k,
   -1*x.b + 4*x.c - 1*x.d + 1*x.e - 2*x.f - 2*x.g + 2*x.i + 3*x.j + 3*x.k,
   2*x.b - 1*x.c + 2*x.d - 2*x.e + 4*x.f - 3*x.g + 3*x.i + 1*x.j + 1*x.k,
   -2*x.b + 1*x.c - 2*x.d + 2*x.e + 3*x.f + 3*x.g + 4*x.i - 1*x.j - 1*x.k,
   -3*x.b - 2*x.c + 4*x.d + 3*x.e + 1*x.f + 1*x.g - 1*x.i + 2*x.j + 2*x.k,
   4*x.b - 2*x.c - 3*x.d + 3*x.e + 1*x.f + 1*x.g - 1*x.i + 2*x.j + 2*x.k,
   7*x.a,
   3*x.b + 2*x.c + 3*x.d + 4*x.e - 1*x.f - 1*x.g + 1*x.i - 2*x.j - 2*x.k,
   1*x.b + 3*x.c + 1*x.d - 1*x.e + 2*x.f + 2*x.g - 2*x.i + 4*x.j - 3*x.k,
   1*x.b + 3*x.c + 1*x.d - 1*x.e + 2*x.f + 2*x.g - 2*x.i - 3*x.j + 4*x.k⟩

def tick (x : V) (u v : Int) : V :=
  ⟨x.b+x.e+u, x.a+x.c, x.b+x.d, x.c,
   x.a+x.f+x.g, x.e, x.e+x.h, x.g+x.i+v, x.h+x.j+x.k, x.i, x.i⟩

theorem square (x : V) : M (M x) = scale (scale x) := by
  apply V.ext <;> simp only [M, scale] <;> omega

theorem commutes (x : V) (u v : Int) :
    M (tick x u v) = tick (M x) (7*v) (7*u) := by
  apply V.ext <;> simp only [M, tick] <;> omega

theorem fixes : M one = scale one := by decide +kernel
theorem swaps : M atA = scale atH := by decide +kernel

def drive (x : V) (u v : Nat → Int) : Nat → V
  | 0 => x
  | n+1 => tick (drive x u v n) (u n) (v n)

theorem driven (x y : V) (h : M x = scale y) (u v : Nat → Int) (n : Nat) :
    M (drive x u v n) = scale (drive y v u n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [drive, drive, commutes, ih]
    apply V.ext <;> simp only [tick, scale] <;> omega

def silent : Nat → Int := fun _ => 0

theorem response (x y : V) (h : M x = scale y) (u : Nat → Int) (n : Nat) :
    (drive x u silent n).a = (drive y silent u n).h := by
  have e := congrArg V.h (driven x y h u silent n)
  simp only [M, scale] at e
  omega

theorem all_lengths (u : Nat → Int) (n : Nat) :
    (drive one u silent n).a = (drive one silent u n).h ∧
    (drive atA u silent n).a = (drive atH silent u n).h :=
  ⟨response one one fixes u n, response atA atH swaps u n⟩

#print axioms square
#print axioms commutes
#print axioms all_lengths
end Twin
