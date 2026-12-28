import Ternary.CisticolaRelabel

/-! Retaining a marked side in an arbitrary position. -/
namespace Ternary.Cisticola
open Lower Chart
set_option maxHeartbeats 2790000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {I J : Type} {X Y : Path I} {i : I} {u : Cut} {f : I → Fin d}
def takeCut (L : List (Box (d+1))) (i : Fin (d+1)) (u : Cut) :=
  match u with
  | none => singles L i
  | some v => restrictList L i v

theorem take_child (L : List (Box (d+1))) (i : Fin (d+1)) (u : Cut) :
    Child L i (takeCut L i u) := by
  cases u with
  | none => exact child_free _ _
  | some _ => exact child_fixed _ _ _

theorem take_even (h : FlareCut.Balanced L) (i : Fin (d+1)) (u : Cut) :
    FlareCut.Balanced (takeCut L i u) := by
  cases u with
  | none => exact LimeFree.evenSingles h i
  | some _ => exact LimeProfile.fixed h i _

theorem flag_equal (i : Fin (d+1)) (b : Box (d+1)) :
    HaloAxis.flag i b = shows none (axis b i) := by
  unfold HaloAxis.flag
  cases axis b i <;> rename_i v <;> revert v <;> decide

theorem letter_equal (s : Side) (v : Fin 3) : s.hit v = shows (some v) s := by
  cases s <;> rename_i a <;> revert a v <;> decide

theorem take_witness {i : Fin (d+1)} {a : Box d} (m : a∈takeCut L i u) :
    ∃ b∈L, a=shrink b i ∧ shows u (axis b i)=1 := by
  cases u with
  | none =>
    obtain ⟨b,hb,t⟩ := List.mem_flatMap.mp m
    obtain ⟨y,w⟩ := List.mem_replicate.mp t
    rw [flag_equal] at y
    exact ⟨b,hb,w,by unfold shows at y ⊢;omega⟩
  | some v =>
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp m
    obtain ⟨t,z⟩ := List.mem_filter.mp hb
    refine ⟨b,t,rfl,?_⟩
    rw [←letter_equal]
    simpa using z

theorem take_price (L : List (Box (d+1))) (i : Fin (d+1)) (u : Cut) (g : Box d → Nat) :
    total (takeCut L i u) g=total L (fun b => shows u (axis b i)*g (shrink b i)) := by
  cases u with
  | some v => simp only [takeCut,restrict_total,letter_equal]
  | none =>
    change total (singles L i) g=_
    induction L with
    | nil => rfl
    | cons b L ih =>
      rw [show singles (b::L) i = List.replicate (HaloAxis.flag i b) (shrink b i) ++ singles L i
          by simp [singles],total_cons,flag_equal]
      have hf : shows none (axis b i)=0 ∨ shows none (axis b i)=1 := by unfold shows;omega
      rcases hf with e|e <;> simp [e,ih]

end Ternary.Cisticola
