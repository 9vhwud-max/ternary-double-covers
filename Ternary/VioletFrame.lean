import Ternary.VioletBill

/-! Apply the minimum theorem at an arbitrary cut of the original six-cube. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat}

def away (s : Fin (d+1)) (k : Fin d) : Fin (d+1) :=
  ⟨if k.val < s.val then k.val else k.val+1,by split <;> omega⟩

theorem away_axis (x : Box (d+1)) (s : Fin (d+1)) (k : Fin d) :
    axis (shrink x s) k = axis x (away s k) := by
  induction d with
  | zero => exact Fin.elim0 k
  | succ d ih =>
    cases s using Fin.cases with
    | zero =>
      have e : away 0 k = k.succ := by apply Fin.ext; simp [away]
      rw [e]; rfl
    | succ s =>
      cases k using Fin.cases with
      | zero =>
        have e : away s.succ 0 = 0 := by apply Fin.ext; simp [away]
        rw [e]; rfl
      | succ k =>
        have e : away s.succ k.succ = (away s k).succ := by
          apply Fin.ext; simp only [away, Fin.val_succ]; split <;> split <;> omega
        rw [e]; exact ih x.2 s k

theorem away_ne (s : Fin (d+1)) (k : Fin d) : s ≠ away s k := by
  intro h
  have p := congrArg Fin.val h
  simp only [away] at p
  split at p <;> omega

theorem away_sep {s : Fin (d+1)} {i j : Fin d} (h : i ≠ j) : away s i ≠ away s j := by
  intro e
  have p := congrArg Fin.val e
  simp only [away] at p
  split at p <;> split at p <;> omega

abbrev I := Fin 6
abbrev Letter := Fin 3

def Six (s a b c i j : I) : Prop :=
  s≠a ∧ s≠b ∧ s≠c ∧ s≠i ∧ s≠j ∧ a≠b ∧ a≠c ∧ a≠i ∧ a≠j ∧
  b≠c ∧ b≠i ∧ b≠j ∧ c≠i ∧ c≠j ∧ i≠j ∧ ∀ t, t=s ∨ t=a ∨ t=b ∨ t=c ∨ t=i ∨ t=j

theorem lift_six (s : I) {a b c i j : Fin 5} (h : Five j a b c i) :
    Six s (away s a) (away s b) (away s c) (away s i) (away s j) := by
  obtain ⟨ja,jb,jc,ji,ab,ac,ai,bc,bi,ci,all⟩ := h
  refine ⟨away_ne _ _,away_ne _ _,away_ne _ _,away_ne _ _,away_ne _ _,
    away_sep ab,away_sep ac,away_sep ai,away_sep ja.symm,away_sep bc,
    away_sep bi,away_sep jb.symm,away_sep ci,away_sep jc.symm,away_sep ji.symm,?_⟩
  intro t
  by_cases e : t=s
  · exact Or.inl e
  have old : ∀ x y : Fin 6, y ≠ x → ∃ r : Fin 5, y=away x r := by decide +kernel
  obtain ⟨r,v⟩ := old s t e
  rw [v]
  rcases all r with h|h|h|h|h <;> simp [h]

variable {L : List (Box 6)} {s a b c i j : I} {u : Letter}

def bit (x : Box 6) (k : I) := isPair (axis x k)

def row (L : List (Box 6)) (s : I) (u : Letter) (a b c i j : I) (g : Price) :=
  total L (fun x => (axis x s).hit u * g (bit x a) (bit x b) (bit x c) (bit x i) (bit x j))

structure Frame (L : List (Box 6)) (s : I) (u : Letter) (a b c i j : I) : Prop where
  sep : Six s a b c i j
  cost : ∀ g, row L s u a b c i j g = seven g

theorem row_reduce (L : List (Box 6)) (s : I) (u : Letter) (a b c i j : Fin 5)
    (g : Price) :
    row L s u (away s a) (away s b) (away s c) (away s i) (away s j) g =
      total ((restrictList L s u).map (arrange j a b c i)) (charge g) := by
  have law (A : List (Box 5)) :
      total (A.map (arrange j a b c i)) (charge g) =
        total A (fun x => charge g (arrange j a b c i x)) := by
    induction A <;> simp_all only [List.map_nil,List.map_cons,total_nil,total_cons]
  rw [law,restrict_total]
  simp only [row,bit,charge,arrange,away_axis]

theorem frame_of_minimum (h : Double L) (m : (restrictList L s u).length = 41) :
    ∃ a b c i j, Frame L s u a b c i j := by
  obtain ⟨j,a,b,c,i,w,r,_,e⟩ := minimum_support (restrict_double h s u) m
  have d := lift_six s r
  have t (g) := (row_reduce L s u a b c i j g).trans
    (price_eq ((restrictList L s u).map (arrange j a b c i)) g)
  rcases e with e|e|e
  · refine ⟨away s b,away s c,away s a,away s i,away s j,?_,?_⟩
    · obtain ⟨vsa,vsb,vsc,vsi,vsj,vab,vac,vai,vaj,vbc,vbi,vbj,vci,vcj,vij,full⟩ := d
      refine ⟨vsb,vsc,vsa,vsi,vsj,vbc,vab.symm,vbi,vbj,vac.symm,vci,vcj,vai,vaj,vij,?_⟩
      intro k0
      rcases full k0 with h|h|h|h|h|h <;> simp [h]
    · intro g
      have b0 := t (shift0 g)
      rw [e,bill0] at b0
      exact b0
  · refine ⟨away s a,away s c,away s b,away s i,away s j,?_,?_⟩
    · obtain ⟨vsa,vsb,vsc,vsi,vsj,vab,vac,vai,vaj,vbc,vbi,vbj,vci,vcj,vij,full⟩ := d
      refine ⟨vsa,vsc,vsb,vsi,vsj,vac,vab,vai,vaj,vbc.symm,vci,vcj,vbi,vbj,vij,?_⟩
      intro k0
      rcases full k0 with h|h|h|h|h|h <;> simp [h]
    · intro g
      have b1 := t (shift1 g)
      rw [e,bill1] at b1
      exact b1
  · refine ⟨away s a,away s b,away s c,away s i,away s j,d,?_⟩
    intro g
    rw [t,e,bill2]

end Ternary.Violet
