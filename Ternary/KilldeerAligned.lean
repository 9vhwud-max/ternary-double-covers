import Ternary.KilldeerAlignment

/-! Two equal transverse hole positions drop the core cap by three. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- Count a stripe from its second axis, including unselected planes. -/
theorem stripe_surface (L : List (Box 6)) (s t j a : I) (i v : Letter) :
    Kestrel.surface (fun w u => cell L s t j u v w (stripe s t j a i)) =
      4*cutFee L t v (stripe s t j a i) := by
  simp only [cell_rot L s t j]
  rw [plane_cell]
  unfold cutFee
  rw [← total_scale]
  apply congrArg (total L)
  funext x
  by_cases p : core s t j x=1
  · obtain ⟨b,_,d,_⟩ := core_data p
    rcases hit_cases x t v with y|y <;> unfold ht at y <;> simp [b,d,y] <;> omega
  have y : core s t j x=0 := by
    unfold core heavy rk Kestrel.mark at p ⊢
    by_cases a : front s t j x=3 <;> by_cases b : back s t j x=0 <;>
      simp [a,b] at p ⊢
  simp [Kestrel.stripe,y]

theorem stripe_twice (L : List (Box 6)) (s t j a : I) (i : Letter) :
    sum3 (fun v => cutFee L t v (stripe s t j a i))=2*total L (stripe s t j a i) := by
  unfold cutFee
  rw [Sora.sum3tot,← total_scale]
  apply congrArg (total L)
  funext x
  change sum3 (fun v => ht x t v * stripe s t j a i x) = _
  rw [Kestrel.sum_right,hit_sum]
  by_cases p : core s t j x=1
  · rw [(core_data p).2.1]
  have y : core s t j x=0 := by
    unfold core heavy rk Kestrel.mark at p ⊢
    by_cases a : front s t j x=3 <;> by_cases b : back s t j x=0 <;>
      simp [a,b] at p ⊢
  simp [Kestrel.stripe,y]

theorem stripe_pairs (h : Double L) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (n : u≠α) (y : r≠α) (p : u≠r)
    (k : weak L s t j u l z=1) (q : weak L s t j r l z=1)
    (i : Letter) : total L (stripe s t j a i)≤5 := by
  obtain ⟨m,o,b⟩ := shared_core h d f e i
  let T := fun v => cutFee L t v (stripe s t j a i)
  let Y := cells L s t j (stripe s t j a i)
  let P := fun v w => sum3 (fun u => Y u v w)
  have U (v w : Letter) : P v w≤6 :=
    sum_bound (g:=fun _ => 2) (fun u => common_cap h e b u v w)
  have S (v) : sum3 (P v)=4*T v := stripe_surface L s t j a i v
  have D (v) : T v≤4 := by
    have a : sum3 (P v)≤18 := sum_bound (g:=fun _ => 6) (U v)
    have := S v
    omega
  have z' : P l z≤2 := by
    unfold P Y cells
    rw [Sora.perm3 _ n y p,site_empty h (d u n) k,site_empty h (d r y) q]
    have := common_cap h e b α l z
    omega
  have a' : T l≤3 := by
    obtain ⟨v,w,y,h,j'⟩ := Sora.other z
    have a₁ := S l
    rw [Sora.perm3 _ y h j'] at a₁
    have := U l v; have := U l w
    omega
  obtain ⟨v,w,y,h,j'⟩ := Sora.other l
  have j₁ : sum3 T=2*total L (stripe s t j a i) := stripe_twice L s t j a i
  rw [Sora.perm3 _ y h j'] at j₁
  have := D v; have := D w
  omega

theorem aligned_bound (h : Double L) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (n : u≠α) (y : r≠α) (p : u≠r)
    (k : weak L s t j u l z=1) (q : weak L s t j r l z=1) :
    total L (core s t j)≤15 := by
  rw [split_core e]
  exact sum_bound (g:=fun _ => 5) (stripe_pairs h d f e n y p k q)

end Ternary.Killdeer
