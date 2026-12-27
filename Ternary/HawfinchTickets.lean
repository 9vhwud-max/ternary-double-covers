import Ternary.HawfinchPeel

/-! Read the heavy projection back in the original list, with actual counts. -/
namespace Ternary.Hawfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

def unit (s : Side) := 2-DawnMix.size s

def singlesAt (A : List (Box d)) (i : Fin d) :=
  total A (fun b => unit (axis b i))

def tickets (A : List (Box d)) (i j : Fin d) (v : Fin 3) :=
  total A (fun b => unit (axis b i)*(if axis b j=.omitOne v then 1 else 0))

def Together (A : List (Box d)) (i j k : Fin d) :=
  ∀ v, ∃ b∈A, axis b j=.omitOne v ∧
    (∃ t, axis b i=.one t) ∧ ∃ t, axis b k=.one t

theorem ticket_frame {n : Nat} {B : List (Box n)} {f : Fin n → Fin d}
    {r : Box d → Box n} (p : Frame A B f r) (a b : Fin n) (v : Fin 3) :
    tickets B a b v ≤ tickets A (f a) (f b) v := by
  simpa only [tickets,p.read] using p.prices
    (fun t => unit (axis t a)*(if axis t b=.omitOne v then 1 else 0))

theorem together_frame {n : Nat} {B : List (Box n)} {f : Fin n → Fin d}
    {r : Box d → Box n} (p : Frame A B f r) {a b c : Fin n} (h : Together B a b c) :
    Together A (f a) (f b) (f c) := by
  intro v
  obtain ⟨z,hz,he,⟨u,hu⟩,t,ht⟩ := h v
  obtain ⟨x,hx,rfl⟩ := p.member z hz
  exact ⟨x,hx,(p.read _ _).symm.trans he,⟨u,(p.read _ _).symm.trans hu⟩,
    t,(p.read _ _).symm.trans ht⟩

theorem ticket_free (L : List (Box (d+1))) (i) (j : Fin d) (v : Fin 3) :
    tickets L i (old i j) v = pop (singles L i) j v := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have hf : HaloAxis.flag i b=0 ∨ HaloAxis.flag i b=1 := by
      unfold HaloAxis.flag
      have := Flare.sizes (axis b i)
      omega
    unfold tickets pop at *
    rw [show singles (b::L) i=List.replicate (HaloAxis.flag i b) (shrink b i) ++ singles L i
      by simp [singles],total_cons,ih]
    change HaloAxis.flag i b * _ + _ = _
    rcases hf with h|h <;> simp [h,old_box]

theorem together_free (h : Joint (singles L i) j k) : Together L i (old i j) (old i k) := by
  intro v
  obtain ⟨a,ha,he,t,ht⟩ := h v
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp ha
  obtain ⟨hn,rfl⟩ := List.mem_replicate.mp hm
  have hs : ∃ u, axis b i=.one u := by
    unfold HaloAxis.flag at hn
    cases hg : axis b i with
    | one u => exact ⟨u,rfl⟩
    | omitOne u => rw [hg,show DawnMix.size (.omitOne u)=2 from side_mass _] at hn;omega
  exact ⟨b,hb,by rw [←old_box];exact he,hs,t,by rw [←old_box];exact ht⟩

end Ternary.Hawfinch
