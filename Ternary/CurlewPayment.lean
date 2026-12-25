import Ternary.CurlewTen

/-! A ray raises the two-line fee and isolates any minimum blank. -/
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
theorem poor (h : Double B) (e : basic (C B 0) (C B 1) (C B 2))
    (small : C B 0≤2) (j : Fin 5) : Xi B j=0 ∨ 3≤Xi B j := by
  rcases e with ⟨a,b,_⟩|⟨a,b,c⟩|⟨a,_,_⟩
  · obtain ⟨s,t,z⟩ := star h a b
    by_cases q : j=s
    · rw [q]; omega
    exact .inl (z _ q)
  · exact weak_column h (by simp [weak,a,b,c]) _
  omega

theorem Ten.pay (T : Ten A) (u : Xi A r=2) (z : Xi A i=0)
    (p : spoke A i=2) : 10≤dues A r := by
  by_cases s : 10≤dues A r
  · exact s
  have ri : r≠i := by intro q; subst i; omega
  have x := T.ray (.inl u) z p
  have f := T.cut r; rw [u] at f
  obtain ⟨v,w,k,wv,kv,wk,y,g⟩ := f.one (by decide) (by omega)
  have off (t : Z) (q : basic (dots A r t) (col A r t) (rows A r t)) :
      Y A r i t=0 := by
    have l : col A r t = C (restrictList A r t) 1 := sumY A r t
    rw [l] at q
    have m := poor (restrict_double T.double r t) q (f.cap t).1 (drop r i)
    rw [line A ri] at m
    have := Y_cap A r i ri t; omega
  have e := Y_sum A r i ri
  rw [perm3 _ wv kv wk,off w y,off k g] at e
  have := Y_cap A r i ri v; omega

theorem Ten.alone (T : Ten A) (F : Split A r s) (z : Xi A i=0)
    (k : dues A i=10) : spoke A r=6 ∧
      ∀ j, j≠i → Xi A j=0 → 3≤spoke A j ∧ 11≤dues A j := by
  have t := (T.blank z).2.2 k
  have x := T.ray (.inl F.left) z t.1
  have v := F.left
  have ir : i≠r := by intro w; subst i; omega
  have q : Xij A i r=2 := (Xij_symm _ _ _).trans x
  obtain ⟨l,il,rl,f,h,g⟩ := (T.pins z t.1).fork ir (by omega) t.2
  refine ⟨by omega,?_⟩
  intro j ji y
  have b := T.blank y
  have u : spoke A j≠2 := by
    intro a
    have := T.ray (.inl F.left) y a
    by_cases p : j=l
    · subst j; omega
    have := g j ji p; omega
  omega

end Ternary.Curlew
