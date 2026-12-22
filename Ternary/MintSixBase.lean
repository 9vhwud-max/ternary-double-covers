import Ternary.LimeRate

/-! The common parity profile on a pure tricolour axis with pairs of
occurrences in each hue. All counts below allow repeated occurrences. -/
namespace Ternary.MintSix
open Lower Chart DawnMix CometCore HaloAxis SupportCode Beacon KiteFace
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2400000
variable {d : Nat} {A : List (Box (d+1))}

def freeCost (A : List (Box (d+1))) (i : Fin (d+1)) :=
  census 1 1 (fun x => bit A (KiteFace.star i x))

def group (A : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :=
  (hue A i v).map (fun b => shrink b i)

theorem fixed (i : Fin (d+1)) (all : ∀ b ∈ A, ∃ v, axis b i = .omitOne v)
    {v j k : Fin 3} (u : v ≠ j) (w : v ≠ k) (z : j ≠ k) :
    (restrictList A i v).Perm (group A i j ++ group A i k) := by
  induction A with
  | nil => exact List.Perm.refl _
  | cons b L ih =>
    obtain ⟨t,e⟩ := all b List.mem_cons_self
    have r := ih (fun a m => all a (List.mem_cons_of_mem _ m))
    rcases (show t=v ∨ t=j ∨ t=k by omega) with rfl|rfl|rfl
    · simpa [restrictList,group,hue,Side.hit,e,u,w] using r
    · simpa [restrictList,group,hue,Side.hit,e,u,z] using r.cons (shrink b i)
    · have m : (shrink b i::restrictList L i v).Perm
          (group L i j ++ shrink b i::group L i t) :=
        (r.cons (shrink b i)).trans List.perm_middle.symm
      simpa [restrictList,group,hue,Side.hit,e,w,Ne.symm z] using m

theorem two (i : Fin (d+1)) {v : Fin 3} (s : (hue A i v).length = 2) :
    ∃ a b, group A i v = [a,b] := by
  have k : (group A i v).length = 2 := by simpa [group] using s
  generalize group A i v = L at *
  cases L with
  | nil => contradiction
  | cons b L =>
    cases L with
    | nil => simp at k
    | cons c L =>
      have e : L=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at k;omega)
      exact ⟨b,c,by rw [e]⟩

theorem common (p : ∀ t, tally A t % 2 = 0)
    (i : Fin (d+1)) (all : ∀ b ∈ A, ∃ v, axis b i = .omitOne v)
    {v : Fin 3} {a b : Box d} (r : group A i v = [a,b]) :
    freeCost A i + 2*jointSize a b = 2*2^d := by
  have point (x : Window d) : bit A (KiteFace.star i x) + 2*(oddHit x a * oddHit x b) =
      oddHit x a + oddHit x b := by
    have s : score (hue A i v) i x = vol x a + vol x b := by
      have t : score (hue A i v) i x = total (group A i v) (vol x) := by
        simp [KiteFace.score,group,total,HaloAxis.traceAt,Function.comp_def]
      simp [t,r]
    obtain ⟨m,n⟩ := counts3 i all v x
    have u := FlareCut.evenTotal (LimeProfile.fixed p i v) x
    have h : oddHit x a = 0 ∨ oddHit x a = 1 := by unfold oddHit;omega
    rcases h with h|h <;> rw [h] <;> unfold bit oddHit at * <;> omega
  have q := congrArg (census 1 1) (funext point)
  simp only [census_add,census_mul,odd_count] at q
  rw [Nat.two_mul (2^d)]
  exact q

end Ternary.MintSix
