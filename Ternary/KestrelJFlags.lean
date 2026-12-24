import Ternary.KestrelSquare

/-! A J cut separates the point core from the two small ranks. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

/-- A core box is a point on the rear triple, paired on the whole front triple. -/
def core (s t j : I) : Weight := fun x => heavy s t j x * rk s t j 0 x
def live (s t j : I) : Weight := fun x => rk s t j 1 x + rk s t j 2 x
def low (s t j : I) : Weight := fun x =>
  if back s t j x < 3 ∧ core s t j x=0 then 1 else 0

theorem rk_rot (s t j : I) (k : Nat) : rk s t j k = rk t j s k := by
  unfold rk; rw [back_rot s t j]
theorem core_rot (s t j : I) : core s t j = core t j s := by
  unfold core; rw [heavy_rot s t j,rk_rot s t j]
theorem live_rot (s t j : I) : live s t j = live t j s := by
  unfold live; rw [rk_rot s t j,rk_rot s t j]
theorem low_rot (s t j : I) : low s t j = low t j s := by
  unfold low; rw [back_rot s t j,core_rot s t j]

theorem J_back (f : Frame L s u a b c t j) (x : Box 6) :
    back s t j x = bit x a + bit x b + bit x c := by
  unfold back front; rw [f.sep.mass]; omega

def badFlag (r c t j : Nat) :=
  if r=0 then mark (t+j) 2 else if r=1 then mark (c+t+j) 1 * c
  else if r=2 then mark (c+t+j) 0 else 1

theorem J_flags (f : Frame L s u a b c t j) {x : Box 6}
    (p : x∈L) (i : ht x s u=1) :
    (back s t j x = 0 → bit x t=1 ∧ bit x j=1) ∧
    (back s t j x = 1 → bit x c=1 ∧ bit x t=0 ∧ bit x j=0) ∧
    (back s t j x = 2 → bit x c=0 ∧ bit x t=0 ∧ bit x j=0) := by
  let g : Price := fun a b c t j => if badFlag (a+b+c) c t j=1 then 0 else 1
  have z := f.cost g
  have d : total L (fun x => ht x s u *
      g (bit x a) (bit x b) (bit x c) (bit x t) (bit x j)) = 0 := z
  have y := Nat.le_trans (Sora.term p _) (Nat.le_of_eq d)
  rw [i,Nat.one_mul] at y
  have h : badFlag (back s t j x) (bit x c) (bit x t) (bit x j)=1 := by
    rw [J_back f]
    unfold g at y; split at y <;> omega
  have := bits x t; have := bits x j; have := bits x c
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · simp [e,badFlag,mark] at h; omega
  · rw [e] at h
    change (if bit x c + bit x t + bit x j=1 then 1 else 0) * bit x c=1 at h
    split at h <;> simp only [Nat.one_mul,Nat.zero_mul] at h <;> omega
  · simp [e,badFlag,mark] at h; omega

theorem J_shape (d : Slot L true s t j u) {x : Box 6} (p : x∈L)
    (i : ht x s u=1) :
    (back s t j x=0 → bit x t=1 ∧ bit x j=1) ∧
    (back s t j x=1 ∨ back s t j x=2 → bit x t=0 ∧ bit x j=0) := by
  obtain ⟨a,b,c,f⟩ := d
  obtain ⟨m,n,r⟩ := J_flags f p i
  exact ⟨m,fun y => y.elim (fun e => (n e).2) (fun e => (r e).2)⟩

theorem J_paired (h : Block L o true s t j) {x : Box 6} (p : x∈L)
    (b : bit x s=1) :
    (back s t j x=0 → bit x t=1 ∧ bit x j=1) ∧
    (back s t j x=1 ∨ back s t j x=2 → bit x t=0 ∧ bit x j=0) := by
  obtain ⟨u,i,n⟩ := meet x b o
  exact J_shape (h.fst u i) p n

theorem J_support (h : Block L o true s t j) {x : Box 6} (p : x∈L) :
    (back s t j x=0 → front s t j x=0 ∨ front s t j x=3) ∧
    (back s t j x=1 ∨ back s t j x=2 → front s t j x≤1) := by
  have a := J_paired h p
  have b := J_paired h.rot p
  have c := J_paired h.rot.rot p
  rw [← back_rot s t j] at b
  rw [← back_rot t j s,← back_rot s t j] at c
  have := bits x s; have := bits x t; have := bits x j
  unfold front; constructor <;> intro d <;> omega

theorem J_seen (h : Block L o true s t j) {x : Box 6} (p : x∈L) (e : u≠o s)
    (i : ht x s u=1) :
    core s t j x = rk s t j 0 x ∧
      low s t j x = live s t j x ∧
      (low s t j x=1 → bit x t=0 ∧ bit x j=0) := by
  have g := J_shape (h.fst u e) p i
  have z : back s t j x=0 → front s t j x=3 := by
    have k := (J_support h p).1
    unfold front at *; omega
  unfold low live core heavy rk mark
  by_cases m : back s t j x=0
  · simp [m,z m]
  simp only [m,ite_false,Nat.mul_zero]
  by_cases y : back s t j x=1
  · simp [y,g.2 (.inl y)]
  by_cases f : back s t j x=2
  · simp [f,g.2 (.inr f)]
  have d : ¬back s t j x < 3 := by omega
  simp [y,f,d]

end Ternary.Kestrel
