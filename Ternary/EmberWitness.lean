import Ternary.EmberNine

/-! Both pointwise fee bounds are simultaneously attained in
an actual mixed solution with nonconstant tail activity. -/
namespace Ternary.EmberWitness
open DawnMix Ember
set_option maxHeartbeats 4000000

def pairBox (s : Side) (i j k : Fin 3) : Box 4 :=
  (.omitOne i,.omitOne j,.omitOne k,s,())
def pointBox (s : Side) (i j k : Fin 3) : Box 4 :=
  (.one i,.one j,.one k,s,())

def A : List (Box 4) :=
  let f := pairBox (.one 0)
  let g := pairBox (.omitOne 0)
  [f 0 0 0, f 0 1 1, f 0 2 1, f 1 0 2, f 2 0 2,
   g 1 1 2, g 1 2 0, g 0 0 2, g 0 2 1, g 2 1 1, g 2 0 0]

def U : List (Box 4) :=
  let f := pointBox (.one 0)
  let g := pointBox (.omitOne 0)
  [f 0 0 0, f 0 0 1, f 0 0 2, f 0 1 2, f 0 2 2, f 1 0 1, f 2 0 1,
   g 0 1 0, g 1 0 1, g 2 2 2]
def S := U ++ U

theorem valid : Mixed (A++S) [] := by
  have a : ∀ i j k l : Fin 3, tally (A++S) (i,j,k,l,()) = 2 := by decide +kernel
  intro x
  obtain ⟨i,j,k,l,⟨⟩⟩ := x
  exact (Nat.add_zero _).trans (a i j k l)

theorem shape : Pairs A ∧ Points S := by
  unfold Pairs Points
  decide +kernel

theorem sharp : active A (0,()) = 5 ∧ loss A (0,()) = 1 ∧
    zeros A (0,()) = 4 ∧ burden S (0,()) = 2 := by decide +kernel

theorem regular : ∀ i : Fin 3, i ≠ 0 → active A (i,()) = 6 ∧ loss A (i,()) = 0 ∧
    zeros A (i,()) = 0 ∧ burden S (i,()) = 0 := by decide +kernel

theorem total : EmberAxis.volume (loss A) = 1 ∧ EmberAxis.volume (zeros A) = 4 ∧
    EmberAxis.volume (burden S) = 2 := by decide +kernel

end Ternary.EmberWitness
