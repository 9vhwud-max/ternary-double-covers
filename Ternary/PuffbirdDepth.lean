import Ternary.PuffbirdRanks

/-! Quiet axes and the remaining letter give the depth costs. -/
namespace Ternary.Puffbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

theorem letter_eq (L : List (Box 6)) (s : I) (u : Letter) :
    atLetter L s u=(restrictList L s u).length := by
  have g := restrict_total L s u (fun _ => 1)
  simpa only [atLetter,ht,total_const,Nat.one_mul,Nat.mul_one] using g.symm

theorem unmarked (h : Double L) (p : ¬Violet.Minimum L s u) :
    42≤atLetter L s u := by
  rw [letter_eq]
  have g := five_exact.2 _ (restrict_double h s u)
  unfold Violet.Minimum at p
  omega

theorem last_s (h : Double L) (m : L.length=78) (d : Band L s t j α) :
    42≤atLetter L s α := by
  apply unmarked h
  intro q
  apply Grouse.no_full h m (s:=s)
  intro i
  by_cases n : i=α
  · rwa [n]
  obtain ⟨a,b,c,f⟩ := d i n
  exact f.minimum

theorem quiet_pairs (h : Double L) (m : L.length=78) (q : ¬Ready L j) :
    48≤Goldfinch.S L j := by
  have n := quiet_depth h q
  rw [depth_eq,total_plus,total_const,m] at n
  unfold Goldfinch.S
  omega

theorem rear_pairs (h : Double L) (m : L.length=78) (e : Six s t j a b c)
    (p : ¬Ready L a) (q : ¬Ready L b) (r : ¬Ready L c) :
    144≤Goldfinch.R L s t j := by
  have k : Goldfinch.R L s t j=Goldfinch.S L a+Goldfinch.S L b+Goldfinch.S L c := by
    unfold Goldfinch.R Goldfinch.S
    rw [← total_plus,← total_plus]
    apply Sora.same; intro x _
    exact back_eq e x
  rw [k]
  have := quiet_pairs h m p
  have := quiet_pairs h m q
  have := quiet_pairs h m r
  omega

end Ternary.Puffbird
