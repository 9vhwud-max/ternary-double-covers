import Ternary.NettleLoop

/-! Compare the same plane in two different cuts, retaining both one-axis
counts as well as the point count. -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

variable {A : List (Box 3)} {L : List (Box 4)}

def total3 (B : Fin 3 → List (Box 3)) : P3 :=
  shape (sum3 fun w => C (B w) 0)
    (sum3 fun w => Xi (B w) 0) (sum3 fun w => Xi (B w) 1) (sum3 fun w => Xij (B w) 0 1)
    (sum3 fun w => Xi (B w) 2) (sum3 fun w => Xij (B w) 0 2)
    (sum3 fun w => Xij (B w) 1 2) (sum3 fun w => C (B w) 3)

theorem margins (h : Modular L) (i : Fin 4) :
    total3 (restrictList L i) = Xylem.mass (part L i false) (part L i true) := by
  rw [(bundle h i).total,raw_view,raw_view,raw_view]
  rfl

theorem same_plane (L : List (Box 4)) (v w : Fin 3) (f : Box 2 → Nat) :
    total (restrictList (restrictList L 3 w) 1 v) f =
      total (restrictList (restrictList L 1 v) 2 w) f := by
  simp only [restrict_total]
  apply congrArg (total L)
  funext x
  obtain ⟨a,b,c,e,_⟩ := x
  change e.hit w * (b.hit v * f (a,c,())) = b.hit v * (e.hit w * f (a,c,()))
  ac_rfl

theorem bridge (L : List (Box 4)) (v w : Fin 3) :
    Y (restrictList L 3 w) 1 2 v = Y (restrictList L 1 v) 2 1 w ∧
    Y (restrictList L 3 w) 1 0 v = Y (restrictList L 1 v) 2 0 w ∧
    C (restrictList (restrictList L 3 w) 1 v) 0 =
      C (restrictList (restrictList L 1 v) 2 w) 0 := by
  refine ⟨?_,?_,same_plane L v w _⟩
  · rw [Zinc.one_eq _ _ (show (1 : Fin 3) ≠ 2 by decide)
          (show Zinc.Keeps (1 : Fin 3) 2 1 from by intro; rfl),
        Zinc.one_eq _ _ (show (2 : Fin 3) ≠ 1 by decide)
          (show Zinc.Keeps (2 : Fin 3) 1 1 from by intro; rfl)]
    exact same_plane L v w _
  · rw [Zinc.one_eq _ _ (show (1 : Fin 3) ≠ 0 by decide)
          (show Zinc.Keeps (1 : Fin 3) 0 0 from by intro; rfl),
        Zinc.one_eq _ _ (show (2 : Fin 3) ≠ 0 by decide)
          (show Zinc.Keeps (2 : Fin 3) 0 0 from by intro; rfl)]
    exact same_plane L v w _

def arm (A : List (Box 3)) : Prop :=
    C A 0 = 2 ∧ Xi A 0 = 0 ∧ Xi A 1 = 0 ∧ Xi A 2 = 0 ∧
    perm034 (Xij A 0 1) (Xij A 0 2) (Xij A 1 2) ∧ Xij A 0 1 ≠ 3

private theorem forced (h : Modular A) (ha : C A 0=2) (hi : Xi A 0=0)
    (hk : Xi A 2=0) (p : Xij A 0 2=0) : 0 < votes A 2 1 := by
  have need := required h 2
  rw [sum_frame (show Wren.Frame 2 0 1 from by unfold Wren.Frame; decide),
      diag_votes] at need
  have z := capacity_le h (show (2 : Fin 3) ≠ 0 by decide)
  rw [Xij_symm,hi,p,show capacity 0 0 = 0 by rfl] at z
  omega

theorem plane_price (h : Modular A) (ar : arm A) (v : Fin 3)
    (no : C (restrictList A 1 v) 0 = 0) :
    2*Y A 1 2 v + Xij A 0 1 ≤ 8 ∧ 4*Y A 1 0 v ≤ 3*Xij A 0 1 := by
  obtain ⟨a,i,j,k,pm,ne⟩ := ar
  have hj := Y_cap A 1 2 (by decide) v
  have hd := Y_cap A 1 0 (by decide) v
  rw [Xij_symm A 1 0] at hd
  by_cases b : Xij A 0 1 = 0
  · unfold perm034 at pm
    omega
  have e : Xij A 0 1=4 ∧ (Xij A 1 2 = 0 ∨ (Xij A 1 2 = 3 ∧ Xij A 0 2 = 0)) := by
    unfold perm034 at pm
    omega
  have bound : Y A 1 2 v ≤ 2 := by
    rcases e.2 with r|⟨r,t⟩
    · omega
    exact reverse_bound h (by decide) j k r (forced h a i k t) v
  have := nonunit h 1 2 v no
  have lo := Mallow.low (Active.Modular.restrict h 1 v)
  rw [← two_columns A (show Wren.Frame 1 0 2 from by unfold Wren.Frame; decide)] at lo
  omega

theorem arm_price {B : Fin 3 → List (Box 3)} (h : ∀ w, Modular (B w))
    (ar : ∀ w, arm (B w)) (eq : sum3 (fun w => Xij (B w) 0 1) = 8)
    (v : Fin 3) (no : ∀ w, C (restrictList (B w) 1 v) 0 = 0) :
    sum3 (fun w => Y (B w) 1 2 v) ≤ 8 ∧ sum3 (fun w => Y (B w) 1 0 v) ≤ 6 := by
  have k (w) := plane_price (h w) (ar w) v (no w)
  have := k 0; have := k 1; have := k 2
  simp only [sum3] at eq ⊢
  omega

end Ternary.Nettle
