import Ternary.DawnCutBreak

/-! Full covers, all dimensions. The price is evaluated only on edges
with two unmarked ends. A separate refund pays for arrivals in pairs. -/
namespace Ternary.DawnCut
open Active Active.Refine Lower Chart SupportCode Beacon CometInd CometCore
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 1700000
variable {d : Nat} {L : List (Box d)} {x : Window d}

variable {k : Nat} {p : Box d → Box d → Nat} {V : List (Box d)}

theorem required (h : Obstruction L V) : 2*L.length ≤ CometInd.edges (L++V) + 2 := by
  apply Classical.byContradiction;intro no
  have g := three h.1
  have w := Nat.mul_le_mul_left (2^d)
    (show CometInd.edges (L++V) + L.length + 3 ≤ 3*L.length by omega)
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 3] at w
  have t := h.2.2.2.2.1
  unfold CometCore.Safe at t
  omega

theorem fullThree (h : Double L) :
    3*4^d + 2*pairsSaved L ≤ 2^d*CometInd.edges L + 2*isolated L := by
  have f (x : Window d) :
      3 ≤ 3*duos L (bright x) + duos L (silent x) + boundary L x := by
    have a := remainder h x
    have b := single L x
    omega
  have t := census_mono 1 1 f
  rw [census_const,census_add,census_add,census_mul,show 1+3*1=4 by rfl] at t
  rw [edgesTotal h]
  unfold isolated bulk excess
  omega

theorem fullFive (h : Double L) (price : TrianglePrice L k p) :
    5*k*4^d + 4*k*pairsSaved L ≤
      k*(2^d*(CometInd.edges L + L.length)+2*isolated L) + 2*rate p L := by
  have t := residualFive h price
  rw [Nat.mul_add (2^d),edgesTotal h,marksTotal h]
  grind

theorem direct (h : Double L) (price : TrianglePrice L k p) (pos : 0 < k)
    (cheap : k*(2^d*CometInd.edges L+2*isolated L) + 2*rate p L ≤
      4*k*(2^d*L.length) + 4*k*pairsSaved L) : 2^d ≤ L.length := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < 5 by decide) pos)
  rw [←Nat.mul_pow,show 2*2=4 by rfl]
  have a := fullFive h price
  rw [Nat.mul_add (2^d)] at a
  grind

theorem removal (h : Double L) (price : TrianglePrice L k p) (pos : 0 < k)
    (cheap : k*CometInd.edges L + 2*budget p L ≤ 3*k*L.length) : 2^d ≤ L.length := by
  apply direct h price pos
  have a := Nat.mul_le_mul_left (2^d) cheap
  have b := congrArg (k * ·) (marksTotal h)
  have c := cheaper p L
  grind

def TriangleFree (L : List (Box d)) :=
  ∀ b ∈ L, ∀ c ∈ L, ∀ a ∈ L, b ≠ c → b ≠ a → c ≠ a →
    live b c → live b a → ¬live c a

theorem sparseSix (h : Double L) (tf : TriangleFree L)
    (e : CometInd.edges L ≤ 3*L.length) : 2^d ≤ L.length := by
  let w : Box d → Box d → Nat := fun _ _ => 0
  have y : TrianglePrice L 1 w := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro b m c n a u g v l h1 h2 h3
    exact (tf b m c n a u g v l h1 h2 h3).elim
  have t (A : List (Box d)) : budget w A = 0 := by
    unfold budget w
    induction A <;> simp_all only [duos,Nat.zero_mul,total_const,Nat.zero_add]
  apply removal h y (by decide)
  rw [t];omega

end Ternary.DawnCut
