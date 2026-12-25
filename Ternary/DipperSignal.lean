import Ternary.DipperTiny

/-! At the ordinary letters, one thin cross edge forces two heavy old edges. -/
namespace Ternary.Dipper
open Lower Chart
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding gap
open Myrtle hiding premium
open Hazel Ibis Harrier Petrel

variable {A : List (Box 6)} {B : List (Box 5)} {s r i j k l : Fin 6} {o : Fin 6 → Z}
variable {v w : Z}

theorem Arms.blank (H : Arms A s r o) (p : 0<Xij A i j) (k : Fin 6) (kj : k≠j) (ks : k≠s)
    (v : Z) : Y A i k v=0 := by
  by_cases e : i=k
  · subst k; exact y_self A i v
  have t := Y_cap A i k e v
  rw [H.rest k ks,H.unique p kj] at t
  omega

theorem Arms.no_anchor (H : Arms A s r o) (E : C A 4=18) (ir : i≠r) (is' : i≠s)
    (b : C (restrictList A i v) 1=3) : Y A i s v=0 := by
  obtain ⟨j,ij,jr,js,x,u⟩ := H.pair _ ir is'
  have atV := H.anchor i is' (u s js.symm) v
  have p (w : Z) : Y A i j w+Y A i s w≤C (restrictList A i w) 1 := by
    rw [←sumY]; exact sum_two_le (fun k => Y A i k w) js
  have q (w : Z) : Y A i j w≤3 := by
    have t := H.cuts E ir is' w
    have d := H.anchor i is' (u s js.symm) w
    have e := Y_cap A i j ij w
    rw [H.rest j js,x] at e
    have f : C (restrictList A i w) 1=Y A i j w+Y A i s w := by
      rw [←sumY]
      exact two_terms js (fun k kj ks => H.blank (by omega : 0<Xij A i j) k kj ks w)
    dsimp only at t
    split at d <;> omega
  have g := Y_sum A i j ij
  rw [H.rest j js,x] at g
  obtain ⟨w,m,a,c,e⟩ := other v
  rw [perm3 _ a c e] at g
  have := p v; have := q w; have := q m
  split at atV <;> omega

variable {a c x y z : Fin 5} {P Q U T D J L M N R : Nat}

theorem View.high (F : View B a c x y z P Q U T D J L M N R) (h : Double B)
    (m : C B 0=0) (n : C B 1=3) (g : L=0) (t : M=0) (u : N=0) (w : R=0) :
    Reading (C B 2) P Q U T D J := by
  have b (i : Fin 5) (ia : i≠a) : Xi B i=0 := by
    rcases F.all i with e|e|e|e|e
    · exact (ia e).elim
    · rw [e,F.colC,g]
    · rw [e,F.colX,t]
    · rw [e,F.colY,u]
    · rw [e,F.colZ,w]
  rw [←F.p₀,←F.q₀,←F.u₀,←F.b₀,←F.f₀,←F.g₀]
  exact F.reading h (by omega) (by omega) F.alone b


theorem close (m : Reading 10 P Q U T D J) (u : U=2)
    (d : (2≤T ∧ D=0 ∧ J=0) ∨ (2≤D ∧ T=0 ∧ J=0) ∨ (2≤J ∧ D=0 ∧ T=0))
    (p : 3≤P → 4≤P) : False := by
  have c := m.mass
  obtain ⟨h,l,y,z⟩ := m.heavy
  rcases d with d|d|d <;> omega

theorem another {a b c d : Z → Nat} (p : Fresh a) (q : Fresh b) (t : Fresh c) (u : Fresh d)
    (e : sum3 a+sum3 b+sum3 c+sum3 d=20) (x : a v=2) :
    (2≤b v ∧ c v=0 ∧ d v=0) ∨ (2≤c v ∧ b v=0 ∧ d v=0) ∨ (2≤d v ∧ c v=0 ∧ b v=0) := by
  have := p.test v
  have := q.test v
  have := t.test v
  have := u.test v
  omega

end Ternary.Dipper
