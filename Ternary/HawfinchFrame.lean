import Ternary.GoldcrestExample
import Ternary.JackdawMain

/-! Carry arbitrary nonnegative prices through a chain of cuts. -/
namespace Ternary.Hawfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

/-- Coordinates retained in a projection are read by f. The box map r
also remembers lost occurrences: the price axiom allows discarding them
but never spending one of them twice. -/
structure Frame {n d : Nat} (A : List (Box d)) (B : List (Box n))
    (f : Fin n → Fin d) (r : Box d → Box n) : Prop where
  inj : ∀ {x y}, f x=f y → x=y
  read : ∀ b k, axis (r b) k=axis b (f k)
  member : ∀ a∈B, ∃ b∈A, a=r b
  prices : ∀ g : Box n → Nat, total B g ≤ total A (fun a => g (r a))

variable {n m : Nat} {B : List (Box n)} {C : List (Box m)}
  {f : Fin n → Fin d} {r : Box d → Box n} {s : Box n → Box m} {g : Fin m → Fin n}

theorem base_frame (A : List (Box d)) : Frame A A id id :=
  ⟨fun e => e,fun _ _ => rfl,fun b hb => ⟨b,hb,rfl⟩,fun _ => Nat.le_refl _⟩

theorem child_frame (c : Child L i A) :
    Frame L A (old i) (fun b => shrink b i) :=
  ⟨fun h => old_inj i _ _ h,fun b k => old_box b i k,c.member,c.prices⟩

theorem link (p : Frame A B f r) (q : Frame B C g s) :
    Frame A C (fun k => f (g k)) (fun b => s (r b)) := by
  refine ⟨fun h => q.inj (p.inj h),fun b k => (q.read _ _).trans (p.read _ _),?_,?_⟩
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := q.member c hc
    obtain ⟨b,hb,rfl⟩ := p.member a ha
    exact ⟨b,hb,rfl⟩
  exact fun u => Nat.le_trans (q.prices u) (p.prices (fun b => u (s b)))

theorem joint_frame (p : Frame A B f r) {a b} (h : Joint B a b) : Joint A (f a) (f b) := by
  intro v
  obtain ⟨c,hc,he,t,ht⟩ := h v
  obtain ⟨z,hz,rfl⟩ := p.member c hc
  exact ⟨z,hz,(p.read _ _).symm.trans he,t,(p.read _ _).symm.trans ht⟩

end Ternary.Hawfinch
