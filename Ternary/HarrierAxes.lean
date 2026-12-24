import Ternary.HarrierBlank

/-! Decomposing all pairs of a section with an isolated fifth vertex. -/
namespace Ternary.Harrier
open Lower Chart
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

variable {f : Fin d → Fin d}

open Hazel Ibis
open Myrtle
variable {A : List (Box 6)} {B : List (Box 5)}

variable {a c x y z : Fin 5}

structure FiveAxes (a c x y z : Fin 5) : Prop where
  ac : a≠c
  ax : a≠x
  ay : a≠y
  az : a≠z
  cx : c≠x
  cy : c≠y
  cz : c≠z
  xy : x≠y
  xz : x≠z
  yz : y≠z

private def tick (a u : Fin 5) := if u=a then 1 else 0

theorem FiveAxes.all (D : FiveAxes a c x y z) (u : Fin 5) :
    u=a ∨ u=c ∨ u=x ∨ u=y ∨ u=z := by
  by_cases e : u=a ∨ u=c ∨ u=x ∨ u=y ∨ u=z
  · exact e
  have g (p : Fin 5) : tick a p+tick c p+tick x p+tick y p+tick z p+tick u p ≤ 1 := by
    have e₀ : a≠u := fun h => e (.inl h.symm)
    have e₁ : c≠u := fun h => e (.inr (.inl h.symm))
    have e₂ : x≠u := fun h => e (.inr (.inr (.inl h.symm)))
    have e₃ : y≠u := fun h => e (.inr (.inr (.inr (.inl h.symm))))
    have e₄ : z≠u := fun h => e (.inr (.inr (.inr (.inr h.symm))))
    by_cases ha : p=a
    · simp [tick,ha,e₀,D.ac,D.ax,D.ay,D.az]
    by_cases hc : p=c
    · simp [tick,hc,e₁,D.ac.symm,D.cx,D.cy,D.cz]
    by_cases hx : p=x
    · simp [tick,hx,e₂,D.ax.symm,D.cx.symm,D.xy,D.xz]
    by_cases hy : p=y
    · simp [tick,hy,e₃,D.ay.symm,D.cy.symm,D.xy.symm,D.yz]
    by_cases hz : p=z
    · simp [tick,hz,e₄,D.az.symm,D.cz.symm,D.xz.symm,D.yz.symm]
    simp [tick,ha,hc,hx,hy,hz]
    split <;> decide
  have h := sumI_mono g
  simp only [sumI_add,show ∀ j, sumI (tick j)=1 from sumI_delta,sumOne] at h
  omega

theorem FiveAxes.sum (D : FiveAxes a c x y z) (F : Fin 5 → Nat) :
    sumI F=F a+F c+F x+F y+F z := by
  have q (p) : F p=F a*tick a p+F c*tick c p+F x*tick x p+F y*tick y p+F z*tick z p := by
    rcases D.all p with hp|hp|hp|hp|hp <;> rw [hp] <;>
      simp [tick,D.ac,D.ax,D.ay,D.az,D.cx,D.cy,D.cz,D.xy,D.xz,D.yz,
        D.ac.symm,D.ax.symm,D.ay.symm,D.az.symm,D.cx.symm,D.cy.symm,D.cz.symm,
        D.xy.symm,D.xz.symm,D.yz.symm]
  have h := congrArg sumI (funext q)
  simp only [sumI_add,sumI_mul,show ∀ j, sumI (tick j)=1 from sumI_delta,Nat.mul_one] at h
  exact h

theorem FiveAxes.mass (D : FiveAxes a c x y z) (B : List (Box 5))
    (s : ∀ j, Xij B a j=0) :
    C B 2=Xij B c x + Xij B y z + Xij B c y + Xij B c z + Xij B x y + Xij B x z := by
  have r := sum_Xij B
  have u (j) : Xij B j j=0 := by simp [Xij]
  have v (j) : Xij B j a=0 := by rw [Xij_symm]; exact s j
  simp only [D.sum,s,u,v,Xij_symm B x c,Xij_symm B y c,Xij_symm B z c,
    Xij_symm B y x,Xij_symm B z x,Xij_symm B z y] at r
  omega

theorem FiveAxes.signal (D : FiveAxes a c x y z)
    (h : Double B) (m : C B 0≤2) (n : C B 1≤3)
    (s : ∀ j, Xij B a j=0) (b : ∀ j, j≠a → Xi B j=0) :
    (3≤Xij B c x ∨ 3≤Xij B c y ∨ 3≤Xij B c z) ∧
    (3≤Xij B c x ∨ 3≤Xij B x y ∨ 3≤Xij B x z) ∧
    (3≤Xij B y z ∨ 3≤Xij B c y ∨ 3≤Xij B x y) ∧
    (3≤Xij B y z ∨ 3≤Xij B c z ∨ 3≤Xij B x z) := by
  have g (p) (pa : p≠a) : ∃ j, p≠j ∧ j≠a ∧ 3≤Xij B p j := by
    obtain ⟨j,pj,ja,r⟩ := needs h m n (b p pa) pa ((Xij_symm B p a).trans (s p))
    exact ⟨j,pj,ja,shout_cost r (b j ja)⟩
  have t (p) (pa : p≠a) : 3≤Xij B p c ∨ 3≤Xij B p x ∨ 3≤Xij B p y ∨ 3≤Xij B p z := by
    obtain ⟨j,_,ja,r⟩ := g p pa
    rcases D.all j with e|e|e|e|e
    · exact (ja e).elim
    · exact .inl (e ▸ r)
    · exact .inr (.inl (e ▸ r))
    · exact .inr (.inr (.inl (e ▸ r)))
    · exact .inr (.inr (.inr (e ▸ r)))
  have diag (p) : Xij B p p=0 := by simp [Xij]
  have u := t c D.ac.symm
  have v := t x D.ax.symm
  have w := t y D.ay.symm
  have l := t z D.az.symm
  rw [diag] at u
  rw [diag,Xij_symm B x c] at v
  rw [diag,Xij_symm B y c,Xij_symm B y x] at w
  rw [diag,Xij_symm B z c,Xij_symm B z x,Xij_symm B z y] at l
  simp only [show ¬ (3:Nat) ≤ 0 by decide,false_or,or_false] at u v w l
  exact ⟨u,v, w.elim (fun h => .inr (.inl h)) (fun h => h.elim (fun k => .inr (.inr k)) Or.inl),
    l.elim (fun h => .inr (.inl h)) (fun h => h.elim (fun k => .inr (.inr k)) Or.inl)⟩

end Ternary.Harrier
