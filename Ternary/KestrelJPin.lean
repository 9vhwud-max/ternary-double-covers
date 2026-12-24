import Ternary.KestrelJFlags

/-! The two rank-one and rank-two margins are each either empty or complete. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

theorem J_numbers (d : Slot L true s t j u) :
    cutFee L s u (rk s t j 1) = 3 ∧ cutFee L s u (rk s t j 2) = 4 ∧
    cutFee L s u (live s t j) = 7 ∧ cutFee L s u (rk s t j 0) = 12 := by
  obtain ⟨a,b,c,f⟩ := d
  have k (n : Nat) : cutFee L s u (rk s t j n) =
      Violet.seven (fun a b c _ _ => mark (a+b+c) n) := by
    rw [← f.cost]
    simp only [cutFee,rk,J_back f,Violet.row]
  refine ⟨k 1,k 2,?_,k 0⟩
  have r : cutFee L s u (live s t j) =
      cutFee L s u (rk s t j 1) + cutFee L s u (rk s t j 2) := by
    simp only [cutFee,live,Nat.mul_add,total_plus]
  rw [r,k,k]; rfl

theorem J_pin (h : Double L) (d : Slot L true s t j u) (v : Letter) :
    cutFee L s u (fun x => ht x t v * live s t j x)=0 ∨
    cutFee L s u (fun x => ht x t v * live s t j x)=7 := by
  obtain ⟨a,b,c,f⟩ := d
  have q : cutFee L s u (fun x => ht x t v * live s t j x) =
      inspect L s u t v (pin j) := by
    unfold cutFee inspect
    apply Sora.same; intro x p
    rcases hit_cases x s u with e|e
    · unfold ht at e; simp [e]
    have eq : pairs x - (bit x s + bit x t) = back s t j x + bit x j := by
      rw [J_back f]; have := f.sep.mass x; omega
    have r := J_flags f p e
    simp only [live,rk,ht,eq,pin,mark]
    by_cases m : back s t j x=0
    · simp [m,(r.1 m).2]
    by_cases n : back s t j x=1
    · simp [n,(r.2.1 n).2.2]
    by_cases y : back s t j x=2
    · simp [y,(r.2.2 y).2.2]
    have a1 : back s t j x + bit x j ≠ 1 := by omega
    have a2 : back s t j x + bit x j ≠ 2 := by omega
    simp [n,y,a1,a2]
  rw [q]
  exact (pinned h (show Place L s u t (.main j) from .main f) v).imp And.right And.right

theorem J_zero (s t j : I) (u v : Letter) {x : Box 6} (e : x∈L)
    (a : ht x s u=1) (r : live s t j x≠0)
    (d : cutFee L s u (fun x => ht x t v * live s t j x)=0) :
    ht x t v=0 := by
  have p := Nat.le_trans (Sora.term e _) (Nat.le_of_eq d)
  change ht x s u * (ht x t v * live s t j x) ≤ 0 at p
  rcases hit_cases x t v with y|y
  · exact y
  rw [a,y,Nat.one_mul,Nat.one_mul] at p; omega

theorem J_all (d : Slot L true s t j u) {x : Box 6} (e : x∈L)
    (a : ht x s u=1) (r : live s t j x≠0)
    (n : cutFee L s u (fun x => ht x t v * live s t j x)=7) :
    ht x t v=1 := by
  have q : cutFee L s u (fun x => ht x t v * live s t j x)=cutFee L s u (live s t j) :=
    n.trans (J_numbers d).2.2.1.symm
  have y := Sora.flawless (by
    intro z _
    rcases hit_cases z t v with i|i <;> simp [i]) q e
  rcases hit_cases x t v with i|i
  · change ht x s u * (ht x t v * live s t j x) = ht x s u * live s t j x at y
    simp [i,a] at y
    omega
  exact i

theorem live_swap (s t j : I) : live s t j = live s j t := by
  have a : front s t j = front s j t := by
    funext x; unfold front; omega
  unfold live rk back; rw [a]

end Ternary.Kestrel
