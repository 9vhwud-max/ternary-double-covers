import Ternary.KestrelSquare

/-! The A table forces equal transverse pair flags and 108 full-square incidences. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

theorem A_flags (f : Slot L false s t j u) {x : Box 6} (p : x∈L) (i : ht x s u=1) :
    bit x t=bit x j := by
  obtain ⟨a,b,c,g⟩ := f
  have r := g.cost (fun t j _ _ _ => if t=j then 0 else 1)
  change cutFee L s u (fun x => if bit x t=bit x j then 0 else 1) = 0 at r
  have w := Sora.term p (fun x => ht x s u * (if bit x t=bit x j then 0 else 1))
  have q : ht x s u * (if bit x t=bit x j then 0 else 1) ≤ 0 := Nat.le_trans w (Nat.le_of_eq r)
  rw [i] at q
  split at q <;> omega

theorem A_second (h : Block L o false s t j) {x : Box 6} (p : x∈L) (i : bit x s=1) :
    bit x t=bit x j := by
  obtain ⟨v,n,m⟩ := meet x i o
  exact A_flags (h.fst v n) p m

theorem A_support (h : Block L o false s t j) {x : Box 6} (p : x∈L) :
    front s t j x=0 ∨ front s t j x=1 ∨ front s t j x=3 := by
  have := A_second h p; have := A_second h.rot p; have := A_second h.rot.rot p
  have := bits x s; have := bits x t; have := bits x j; unfold front; omega

theorem A_plane (h : Block L o false s t j) (n : u≠o s) :
    cutFee L s u (fun x => 2^back s t j x * heavy s t j x) = 108 ∧
    cutFee L s u (fun x => mark (bit x t+bit x j) 0) = 15 := by
  obtain ⟨a,b,c,f⟩ := h.fst u n
  refine ⟨?_,f.cost (fun t j _ _ _ => mark (t+j) 0)⟩
  have g := f.cost (fun t j a b c => 2^(a+b+c) * mark (t+j) 2)
  refine Eq.trans ?_ g
  unfold cutFee Violet.row
  apply Sora.same; intro x p
  have := A_support h p
  unfold front at this
  have := bits x s; have := bits x t; have := bits x j
  have y : heavy s t j x = mark (bit x t+bit x j) 2 := by
    unfold heavy front mark; split <;> split <;> omega
  simp only [back_eq f.sep,y]

theorem A_cut (h : Block L o false s t j) :
    total L (fun x => chosen o s x * (2^back s t j x * heavy s t j x)) = 216 :=
  choose_cost (n:=108) (o:=o) (s:=s) (fun _ n => (A_plane h n).1)

end Ternary.Kestrel
