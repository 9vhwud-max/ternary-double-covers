import Ternary.CurlewTwelve

/-! Potential counterexamples at ten pairs. -/
namespace Ternary.Curlew
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Egret Stilt
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
structure Ten (A : List (Box 6)) : Prop where
  double : Double A
  a : C A 0=0
  b : C A 1=5
  c : C A 2=10
  t : C A 3≤14

theorem Ten.cut (T : Ten A) (i) :
    Sheet 5 10 (Xi A i) (spoke A i) (dues A i) (dots A i) (col A i) (rows A i) := by
  have f := sheet T.double T.a i
  rw [T.b,T.c] at f
  exact f

theorem Ten.total (T : Ten A) : sumI (dues A)≤62 := by
  rw [sum_dues,T.c]; have := T.t; omega

theorem Ten.blank (T : Ten A) (z : Xi A i=0) :
    2≤spoke A i ∧ 10≤dues A i ∧
      (dues A i=10 → spoke A i=2 ∧ ∀ v, rows A i v=8) := by
  have f := T.cut i; rw [z] at f
  obtain ⟨a,b,c⟩ := f.zero
  refine ⟨by omega, by omega,fun d => ?_⟩
  have t := c (by omega)
  exact ⟨by omega,fun v => (t.2 v).2⟩

theorem Ten.pins (T : Ten A) (z : Xi A i=0) (p : spoke A i=2) : Pins A i :=
  Curlew.pins T.double T.a z (by rw [T.b,p])

theorem Ten.ray (T : Ten A) (y : Xi A r=2 ∨ Xi A r=5) (z : Xi A i=0)
    (p : spoke A i=2) : Xij A r i=2 := Curlew.ray T.double T.a T.b y z p

theorem Ten.second (T : Ten A) (u : Xi A r=2) :
    9≤dues A r ∧ (dues A r=9 → 3≤spoke A r) := by
  have f := T.cut r; rw [u] at f
  refine ⟨by have := Curlew.second f (.inl rfl); omega,fun h => ?_⟩
  obtain ⟨v,w,k,wv,kv,wk,y,z⟩ := f.one (by decide) (by omega)
  have e : sum3 (dots A r)=2*2 := f.xs
  rw [perm3 _ wv kv wk] at e
  have := f.cap v; have := f.cap w; have := f.cap k
  unfold basic at y z; omega

theorem Ten.third (T : Ten A) (u : Xi A s=3) :
    8≤dues A s ∧ (dues A s=8 → spoke A s=8) ∧
    (dues A s≤9 → 4≤spoke A s) := by
  have f := T.cut s; rw [u] at f
  have := third_step f (.inl rfl); have := third_far f; omega

end Ternary.Curlew
