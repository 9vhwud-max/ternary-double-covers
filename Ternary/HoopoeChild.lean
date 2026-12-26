import Ternary.HoopoeOld

/-! One occurrence contributes at most once to a cut. -/
namespace Ternary.Hoopoe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

/-- The inequality for all prices keeps track of occurrences, including duplicates. -/
structure Child (L : List (Box (d+1))) (i : Fin (d+1)) (A : List (Box d)) : Prop where
  member : ∀ a∈A, ∃ b∈L, a=shrink b i
  prices : ∀ f : Box d → Nat, total A f ≤ total L (fun b => f (shrink b i))

theorem child_fixed (L : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :
    Child L i (restrictList L i v) := by
  constructor
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨b,(List.mem_filter.mp hb).1,rfl⟩
  intro f
  rw [restrict_total]
  apply total_le
  intro b _
  cases axis b i <;> simp only [Side.hit] <;> split <;> simp

theorem child_free (L : List (Box (d+1))) (i : Fin (d+1)) :
    Child L i (singles L i) := by
  constructor
  · intro a ha
    obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp ha
    exact ⟨b,hb,(List.mem_replicate.mp hm).2⟩
  intro f
  induction L with
  | nil => exact Nat.le_refl _
  | cons b L ih =>
    rw [show singles (b::L) i = List.replicate (HaloAxis.flag i b) (shrink b i) ++ singles L i
          by simp [singles],total_cons]
    have hf : HaloAxis.flag i b=0 ∨ HaloAxis.flag i b=1 := by
      unfold HaloAxis.flag
      have := Flare.sizes (axis b i)
      omega
    rcases hf with e|e <;> simp [e] <;> omega

theorem child_hit {i : Fin (d+1)} (r : Child L i A) (j : Fin d) (v : Fin 3) :
    total A (fun a => if axis a j=.omitOne v then 1 else 0) ≤
      total L (fun b => if axis b (old i j)=.omitOne v then 1 else 0) := by
  simpa only [old_box] using r.prices (fun a => if axis a j=.omitOne v then 1 else 0)

end Ternary.Hoopoe
