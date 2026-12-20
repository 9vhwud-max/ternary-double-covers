import Ternary.PowerMean

/-!
# How many different patterns must a double cover use?
The four symbols in a coordinate are the star and the three letters.
Each side singles out an edge of this four-vertex set. A probe either
asks if one vertex belongs to the edge, or ignores the coordinate.
-/
namespace Ternary.Projection
open Lower Chart

abbrev Probe := Option Cut
abbrev Query := Word Probe
abbrev Kernel := Probe → Side → Cut → Nat

def flip : Side → Side
  | .one i => .omitOne i
  | .omitOne i => .one i

def bit : Probe → Side → Bool
  | none, _ => false
  | some v, s => decide (overlap v s = 1)

theorem flip_same (p : Probe) (s t : Side) (e : bit p s = bit p t) :
    bit p (flip s) = bit p (flip t) := by
  cases p with
  | none => rfl
  | some v =>
    cases v <;> cases s <;> cases t <;> revert e <;> rename_i a b <;>
      revert a b <;> first | decide +kernel | (intro a b; rename_i z; revert b a z; decide +kernel)

def signature : {d : Nat} → Query d → Box d → Word Bool d
  | 0, _, _ => ()
  | _+1, p, b => (bit p.1 b.1, signature p.2 b.2)

def size : {d : Nat} → Query d → Nat
  | 0, _ => 0
  | _+1, p => if p.1.isSome then size p.2 + 1 else size p.2

def Represents {d : Nat} (p : Query d) (L R : List (Box d)) : Prop :=
  ∀ b ∈ L, ∃ r ∈ R, signature p b = signature p r

variable {d : Nat}

/-- Pure product distribution on the edge cube. -/
def core (F : Kernel) : {d : Nat} → Query d → Box d → Window d → Nat
  | 0, _, _, _ => 1
  | _+1, p, b, c => F p.1 b.1 c.1 * core F p.2 b.2 c.2

/-- Sum over the original cube and the d cubes with one flipped edge. -/
def spread (F : Kernel) : {d : Nat} → Query d → Box d → Window d → Nat
  | 0, _, _, _ => 1
  | _+1, p, b, c => F p.1 b.1 c.1 * spread F p.2 b.2 c.2 +
      F p.1 (flip b.1) c.1 * core F p.2 b.2 c.2

def weight (W : Probe → Cut → Nat) : {d : Nat} → Query d → Window d → Nat
  | 0, _, _ => 1
  | _+1, p, c => W p.1 c.1 * weight W p.2 c.2

def factors (D : Probe → Nat) : {d : Nat} → Query d → Nat
  | 0, _ => 1
  | _+1, p => D p.1 * factors D p.2

theorem next (f : Window (d+1) → Nat) :
    census 1 1 f = four (fun v => census 1 1 (d:=d) (fun c => f (v,c))) := by
  simp only [census, Nat.one_mul, census_add, four, Nat.add_assoc]

theorem four_scale (f : Cut → Nat) (b : Nat) :
    four (fun v => f v * b) = four f * b := by simp [four,Nat.add_mul]

theorem census_weight (W : Probe → Cut → Nat) (p : Query d) :
    census 1 1 (weight W p) = factors (fun q => four (W q)) p := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [next]
    simp only [weight,census_mul,ih,four_scale,factors]

theorem kernel_size (F : Kernel) {M : Nat} (h : ∀ q s, four (F q s) = M)
    (p : Query d) (b : Box d) :
    census 1 1 (core F p b) = M^d ∧
    census 1 1 (spread F p b) = (d+1)*M^d := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨a,z⟩ := ih p.2 b.2
    constructor
    · rw [next]
      simp only [core,census_mul,a,four_scale,h,Nat.pow_succ']
    · rw [next]
      have plus (f g : Cut → Nat) : four (fun v => f v + g v) = four f + four g := by
        simp only [four]; omega
      simp only [spread,census_add,census_mul,a,z,plus,four_scale,h,Nat.pow_succ]
      grind

theorem all_cost (F : Kernel) {M : Nat} (h : ∀ q s, four (F q s) = M)
    (p : Query d) (L : List (Box d)) :
    census 1 1 (fun c => total L (fun b => spread F p b c)) = (d+1)*M^d*L.length := by
  rw [census_total]
  simp only [(fun b => (kernel_size F h p b).2),total_const]

theorem member_cost {α : Type} {b : α} {L : List α} (f : α → Nat) (hb : b ∈ L) :
    f b ≤ total L f := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    rw [total_cons]
    rcases List.mem_cons.mp hb with rfl|ho
    · omega
    have := ih ho
    omega

theorem witness {L : List (Box d)} (h : Double L) (c : Window d) :
    ∃ b ∈ L, vol c b % 4 ≠ 0 := by
  have := double_mod h c
  suffices ∀ l : List (Box d), total l (vol c) % 4 ≠ 0 →
      ∃ b ∈ l, vol c b % 4 ≠ 0 from this L (by omega)
  intro l
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [total_cons]
    intro hn
    by_cases hb : vol c b % 4 = 0
    · obtain ⟨a,ha,hv⟩ := ih (by omega)
      exact ⟨a,List.mem_cons_of_mem b ha,hv⟩
    exact ⟨b,List.mem_cons_self,hb⟩

end Ternary.Projection
