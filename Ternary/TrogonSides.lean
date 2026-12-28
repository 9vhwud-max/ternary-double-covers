import Ternary.BaldibisPrices

/-! From a four-dimensional cut array to its single-star prisms. -/
namespace Ternary.Trogon
open Lower Chart
set_option maxHeartbeats 2850000
set_option maxRecDepth 4096

open Poliolimnas Baldibis Greylag
abbrev Field := Cut → Cut → Cut → Cut → Nat
abbrev Face := Cut → Cut → Cut → Nat

def cost (q : Face) :=
  Greylag.four fun i => Greylag.four fun j => Greylag.four (q i j)

def core (q : Face) : Cube := fun i j k => q (some i) (some j) (some k)
def headMat (q : Face) : Mat := fun i j => q none (some i) (some j)
def midMat (q : Face) : Mat := fun i j => q (some i) none (some j)
def tailMat (q : Face) : Mat := fun i j => q (some i) (some j) none

def sideA (p : Field) : Face := p none
def sideB (p : Field) : Face := fun a => p a none
def sideC (p : Field) : Face := fun a b => p a b none
def sideD (p : Field) : Face := fun a b c => p a b c none

def faceMass (q : Face) :=
  Baldibis.lower (core q) (headMat q) (midMat q) (tailMat q)

def Rise (u : Cut) (f : Ltr → Nat) := u=none ∧ ∀ i, 2≤f i

def High (p : Field) :=
  ∀ a b c d, a=none ∨ b=none ∨ c=none ∨ d=none → p a b c d=0 →
    Rise a (fun i => p (some i) b c d) ∨ Rise b (fun i => p a (some i) c d) ∨
    Rise c (fun i => p a b (some i) d) ∨ Rise d (fun i => p a b c (some i))

def OddFree (q : Face) :=
  (∀ i j, Greylag.four (fun a => q a (some i) (some j))%2=0) ∧
  (∀ i j, Greylag.four (fun b => q (some i) b (some j))%2=0) ∧
  (∀ i j, Greylag.four (q (some i) (some j))%2=0)

theorem expand (q : Face) :
    faceMass q+tri (fun i => q (some i) none none)+
      tri (fun i => q none (some i) none)+tri (fun i => q none none (some i))+
      q none none none=cost q := by
  simp only [faceMass,Baldibis.lower,core,headMat,midMat,tailMat,
    Poliolimnas.box,sq,tri,cost,Greylag.four]
  omega

theorem step (f : Cut → Nat) (h : Greylag.four f%2=0) :
    (tri (fun i => f (some i))+f none)%2=0 := by
  unfold Greylag.four at h
  simp only [tri];omega

theorem prism {q : Face} (e : OddFree q) (m : cost q≤40) :
    Prism (core q) (headMat q) (midMat q) (tailMat q) := by
  refine ⟨?_,fun i j => step _ (e.1 i j),fun i j => step _ (e.2.1 i j),
    fun i j => step _ (e.2.2 i j)⟩
  have := expand q
  unfold faceMass Baldibis.lower at this
  omega

end Ternary.Trogon
