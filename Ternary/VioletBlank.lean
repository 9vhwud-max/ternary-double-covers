import Ternary.VioletRation

/-! A blank column has to see another pair. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

def two (k : I) : Probe := fun x r => if r=2 then bit x k else 0
def elbow (b k : I) : Probe := fun x r => if r=2 then bit x k * bit x b else 0

def batch (A : List (Box 4)) (k : Fin 4) :=
  total A (fun x => if pairs x=2 then isPair (axis x k) else 0)

theorem blank_pair {A : List (Box 4)} (h : Double A) (k : Fin 4)
    (z : C A 0=0) (o : C A 1 ≤ 5) (t : Xi A k=0) : 0 < batch A k := by
  have g (v : Letter) : 3 ≤ C (restrictList A k v) 1 := by
    have n := odd_row h z k t v
    have w := Y_ne_one h z k t
    rw [← sumY]
    have a := w 0 v; have b := w 1 v; have c := w 2 v; have d := w 3 v
    change 3 ≤ Y A k 0 v + (Y A k 1 v + (Y A k 2 v + (Y A k 3 v + 0)))
    change (Y A k 0 v + (Y A k 1 v + (Y A k 2 v + (Y A k 3 v + 0)))) % 2 = 1 at n
    omega
  have e : C (restrictList A k 0) 1 + C (restrictList A k 1) 1 +
      C (restrictList A k 2) 1 ≤ C A 1+2*batch A k := by
    simp only [C,batch,restrict_total,← total_scale,← total_plus]
    apply total_le; intro x _
    rw [← Nat.add_mul,← Nat.add_mul,side_mass,pairs_shrink x k]
    cases axis x k <;> simp only [isPair] <;> grind
  have := g 0; have := g 1; have := g 2
  omega

variable {L : List (Box 6)} {s t r : I} {u v : Letter}

theorem busy (h : Double L) (hn : s ≠ t) (hs : s ≠ r) (ht : t ≠ r)
    (a : inspect L s u t v wt0 = 0) (b : inspect L s u t v wt1 ≤ 5)
    (z : inspect L s u t v (col r) = 0) :
    0 < inspect L s u t v (two r) := by
  obtain ⟨g,e⟩ := keep s t hn
  obtain ⟨k,hk⟩ := retained hn hs ht g e
  rw [view_at L s u t v g e wt0 (fun x => if pairs x=0 then 1 else 0)
        (fun x => by unfold wt0; rw [rest x s t g e])] at a
  rw [view_at L s u t v g e wt1 (fun x => if pairs x=1 then 1 else 0)
        (fun x => by unfold wt1; rw [rest x s t g e])] at b
  rw [view_at L s u t v g e (col r) (fun x => if pairs x=1 then isPair (axis x k) else 0)
        (fun x => by unfold col; rw [hk,rest x s t g e]; rfl)] at z
  rw [view_at L s u t v g e (two r) (fun x => if pairs x=2 then isPair (axis x k) else 0)
        (fun x => by unfold two; rw [hk,rest x s t g e]; rfl)]
  exact blank_pair (restrict_double (restrict_double h s u) g v) k a b z

end Ternary.Violet
