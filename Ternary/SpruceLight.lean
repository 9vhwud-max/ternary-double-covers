import Ternary.SpruceSetup

/-! Transfer the forced column to all three parallel cuts through an actual box. -/
namespace Ternary.Spruce
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


variable {L : List (Box 5)} {s i j k l : Fin 5} {p q r u : Fin 4}

theorem shine (h : Double L) (hi : Keeps i j p) (hk : Keeps i k q)
    (ik : i ≠ k) (jk : j ≠ k) (empty : Xij L j k=0) (v : Fin 3)
    (z : C (restrictList L i v) 0=0) (x : C (restrictList L i v) 1=3)
    (a : Xi (restrictList L i v) p=0) (b : Xi (restrictList L i v) q=0)
    (w : Xij (restrictList L i v) p q=4) (y : deg (restrictList L i v) p=4) :
    AllLit L j i k := by
  have budget := width1 (restrictList L i v) p
  have e : Aster.budget1 (restrictList L i v) p < 2*Xij (restrictList L i v) p q+9 := by
    unfold Aster.budget1
    omega
  intro p' q' hp' hq' w'
  have lit := Aster.blank_lit (restrict_double h i v) (separate hi hk jk) z a b (by omega) e w'
  have cap := cross_charge L hi hk hp' hq' ik jk v w'
  omega

def Signal (L : List (Box 5)) (i j k l s : Fin 5) : Prop :=
  valid 7 sides (arm L i j k l s)=true ∧
  (fromSide (arm L i j k l s)=true → AllLit L k i s) ∧
  (fromHub (arm L i j k l s)=true → AllLit L s i k) ∧
  (toSide (arm L i j k l s)=true → ¬AllLit L i k s)

theorem light (n : Net L s i j k l)
    (hs : Keeps i s q) (hk : Keeps i k u) (fr : Joint.Frame p q r u) {a b c : Fin 3}
    (z : C (restrictList L i b) 0=0)
    (bp : Xi (restrictList L i b) p=3) (bq : Xi (restrictList L i b) q=0)
    (br : Xi (restrictList L i b) r=0) (bu : Xi (restrictList L i b) u=0)
    (af : Floor (edges (restrictList L i a) p q r u) 4 fixedSide)
    (cf : Floor (edges (restrictList L i c) p q r u) 7 regular)
    (mx : Mix pn (arm L i j k l s)
      (edges (restrictList L i a) p q r u)
      (edges (restrictList L i b) p q r u)
      (edges (restrictList L i c) p q r u)) : Signal L i j k l s := by
  have bf := minimumB (restrict_double n.cov i b) fr z bp bq br bu
  obtain ⟨ok,src,stop⟩ := boundN mx af bf cf
  have sum : C (restrictList L i b) 1=3 := by
    have t := sum_Xi (restrictList L i b); rw [four_sum fr] at t; omega
  obtain ⟨si,_,sk,_,_,ik,_⟩ := n.frame
  refine ⟨ok,?_,?_,?_⟩
  · intro e
    have f := (src (by simp [e])).symm
    simp only [fromSide,Bool.or_eq_true,hits_iff] at e
    have a := Xij_symm (restrictList L i b) u p
    have g := Xij_symm (restrictList L i b) u q
    have y := Xij_symm (restrictList L i b) u r
    have d : Xij (restrictList L i b) u u=0 := by simp [Xij]
    refine shine n.cov hk hs (Ne.symm si) (Ne.symm sk)
      ((Xij_symm _ _ _).trans (n.radial k)) b z sum bu bq ?_ ?_
    · rcases e with e|e <;> rw [e] at f <;> simp only [edges,Six.mk.injEq] at f <;> omega
    · rw [deg,four_sum fr]
      rcases e with e|e <;> rw [e] at f <;> simp only [edges,Six.mk.injEq] at f <;> omega
  · intro e
    have f := (src (by simp [e])).symm
    rw [fromHub,hits_iff] at e
    rw [e] at f
    simp only [edges,Six.mk.injEq] at f
    have a := Xij_symm (restrictList L i b) q p
    have d : Xij (restrictList L i b) q q=0 := by simp [Xij]
    refine shine n.cov hs hk ik sk (n.radial k) b z sum bq bu (by omega) ?_
    rw [deg,four_sum fr]
    omega
  · intro e lit
    have w := lit u q hk hs a
    rw [Xij_symm] at w
    have z' := stop e
    simp only [edges] at z'
    omega

end Ternary.Spruce
