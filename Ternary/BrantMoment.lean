import Ternary.BrantCollision

namespace Ternary.Brant
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover
open Heron Pine
open Auk

/-! Integrated charges for collisions and shared exceptional directions. -/

section
theorem near_mass (h : Double L) (i : Fin d) : tally (busy L [i]) ≤ mass L := by
  have e : 2*tally (busy L [i]) ≤ 2*mass L := busy_mass h [i]
  omega

theorem diagonal (h : Double L) (i k l : Fin d) :
    tally (diag L i k l) ≤ (if l=k then 1 else 0) * mass L := by
  unfold diag tally
  rw [census_mul]
  exact Nat.mul_le_mul_left _ (near_mass h i)

theorem pair_fees (h : Double L) (i j k l : Fin d) :
    tally (fun v => ticket L i j k v * ticket L i j l v) ≤
      (if l=k then 1 else 0) * mass L + 64*haze L +
      4*tally (bill L [i,k,l] j) + 4*tally (bill L [i,j,l] k) +
      4*tally (bill L [i,j,k] l) := by
  have ht := census_mono 1 1 (collision h i j k l)
  simp only [census_add] at ht
  apply Nat.le_trans ht
  apply Nat.add_le_add _ (reach_cost _ _ _)
  apply Nat.add_le_add _ (reach_cost _ _ _)
  apply Nat.add_le_add _ (reach_cost _ _ _)
  exact Nat.add_le_add (diagonal h i k l) (Nat.le_of_eq (rain_count L j k l))

theorem bill_two (h : Double L) (i j : Fin d) :
    sumI (fun k => tally (bill L [i,j] k)) ≤ 6*mass L := by
  have he : 2*sumI (fun k => tally (bill L [i,j] k)) ≤ 12*mass L :=
    bill_bound h [i,j]
  omega

theorem bill_three (h : Double L) (i j k : Fin d) :
    sumI (fun l => tally (bill L [i,j,k] l)) ≤ 12*mass L := by
  have he : 2*sumI (fun l => tally (bill L [i,j,k] l)) ≤ 24*mass L :=
    bill_bound h [i,j,k]
  omega
end

/-! Reindex ordered triples and quadruples, including repetitions. -/

section
abbrev Triple (d : Nat) := Fin d → Fin d → Fin d → Nat
abbrev Quad (d : Nat) := Fin d → Triple d

def triples (f : Triple d) := sumI (fun i => sumI (fun j => sumI (fun k => f i j k)))
def quads (f : Quad d) := sumI (fun i => triples (f i))

theorem triple_mono {f g : Triple d} (h : ∀ i j k, f i j k ≤ g i j k) :
    triples f ≤ triples g := by
  apply sumI_mono; intro i
  apply sumI_mono; intro j
  exact sumI_mono (h i j)

theorem quad_mono {f g : Quad d} (h : ∀ i j k l, f i j k l ≤ g i j k l) :
    quads f ≤ quads g := sumI_mono (fun i => triple_mono (h i))

theorem triple_add (f g : Triple d) :
    triples (fun i j k => f i j k + g i j k)=triples f + triples g := by
  simp only [triples,sumI_add]

theorem quad_add (f g : Quad d) :
    quads (fun i j k l => f i j k l + g i j k l)=quads f + quads g := by
  simp only [quads,triples,sumI_add]

theorem triple_mul (a : Nat) (f : Triple d) :
    triples (fun i j k => a*f i j k)=a*triples f := by
  simp only [triples,sumI_mul]

theorem quad_mul (a : Nat) (f : Quad d) :
    quads (fun i j k l => a*f i j k l)=a*quads f := by
  simp only [quads,triples,sumI_mul]

theorem triple_size (d a : Nat) : triples (d:=d) (fun _ _ _ => a)=d^3*a := by
  simp only [triples,axes_const]; grind

theorem quad_size (d a : Nat) : quads (d:=d) (fun _ _ _ _ => a)=d^4*a := by
  simp only [quads,triples,axes_const]; grind

theorem swap_front (f : Triple d) : triples (fun i j k => f j i k)=triples f :=
  across (fun i j => sumI (fun k => f j i k))

theorem swap_back (f : Triple d) : triples (fun i j k => f i k j)=triples f :=
  axis_eq (fun i => across (fun j k => f i k j))

theorem roll (f : Triple d) : triples (fun i j k => f j k i)=triples f := by
  exact (swap_front (fun i j k => f i k j)).trans (swap_back f)

theorem shuffle1 (f : Quad d) :
    quads (fun i j k l => f i k l j)=quads f := axis_eq (fun i => roll (f i))

theorem shuffle2 (f : Quad d) :
    quads (fun i j k l => f i j l k)=quads f := axis_eq (fun i => swap_back (f i))
end

/-! Cost summaries with no independence assumption between panels. -/

section
noncomputable def fee (L : List (Box d)) : Triple d :=
  fun i j k => tally (bill L [i,j] k)
noncomputable def rate (L : List (Box d)) : Quad d :=
  fun i j k l => tally (bill L [i,j,k] l)

theorem fee_cap (h : Double L) : triples (fee L) ≤ 6*d^2*mass L := by
  have e : triples (fee L) ≤ sumI (fun _ : Fin d => sumI (fun _ : Fin d => 6*mass L)) :=
    sumI_mono fun i => sumI_mono fun j => bill_two h i j
  simp only [axes_const] at e
  grind

theorem rate_cap (h : Double L) : quads (rate L) ≤ 12*d^3*mass L := by
  have e : quads (rate L) ≤ triples (d:=d) (fun _ _ _ => 12*mass L) :=
    sumI_mono fun i => sumI_mono fun j => sumI_mono fun k => bill_three h i j k
  rw [triple_size] at e
  grind

noncomputable def quota (L : List (Box d)) : Quad d :=
  fun _ _ k l => (if l=k then 1 else 0) * mass L

theorem quota_sum (L : List (Box d)) : quads (quota L)=d^3*mass L := by
  unfold quads triples quota
  simp only [show ∀ k : Fin d, sumI (fun l => (if l=k then 1 else 0)*mass L) = mass L from
    fun k => by rw [axis_mul,sumI_delta,Nat.one_mul],axes_const]
  grind

noncomputable def score (L : List (Box d)) : Triple d :=
  fun i j k => tally (good L i j k)
noncomputable def loadAt (L : List (Box d)) : Triple d :=
  fun i j k => tally (ticket L i j k)
noncomputable def paired (L : List (Box d)) : Quad d :=
  fun i j k l => tally (fun v => ticket L i j k v * ticket L i j l v)

theorem first_cost (h : Double L) :
    triples (score L) ≤ 64*d^3*haze L+18*d^2*mass L+8*triples (loadAt L) := by
  have e : triples (score L) ≤ triples (fun i j k => 64*haze L +
      fee L j k i + fee L i k j + fee L i j k +
      4*loadAt L i j k + 4*loadAt L j i k) := triple_mono (fees h)
  rw [triple_add,triple_add,triple_add,triple_add,triple_add,triple_size,
    roll (fee L),swap_back (fee L),triple_mul,triple_mul,swap_front (loadAt L)] at e
  have := fee_cap h
  grind

theorem second_cost (h : Double L) :
    quads (paired L) ≤ 145*d^3*mass L+64*d^4*haze L := by
  have e : quads (paired L) ≤ quads (fun i j k l =>
      quota L i j k l + 64*haze L +
      4*rate L i k l j + 4*rate L i j l k + 4*rate L i j k l) :=
    quad_mono (pair_fees h)
  rw [quad_add,quad_add,quad_add,quad_add,quota_sum,quad_size,
    quad_mul,quad_mul,quad_mul,shuffle1 (rate L),shuffle2 (rate L)] at e
  have := rate_cap h
  grind
end

/-! Moment inequalities with integer weights and possibly empty support. -/

section
theorem sq_amgm (u v : Nat) : 2*u*v ≤ u*u+v*v := by
  rcases Nat.le_total u v with t|t
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le t
    have : 0 ≤ z*z := Nat.zero_le _
    grind
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le t
    have : 0 ≤ z*z := Nat.zero_le _
    grind

/-- Integer integration suffices; no division by a possibly zero count. -/
structure Measure (α : Type) where
  sum : (α → Nat) → Nat
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → sum f ≤ sum g
  add : ∀ f g, sum (fun x => f x+g x)=sum f+sum g
  mul : ∀ r f, sum (fun x => r*f x)=r*sum f

variable {α : Type} (p : Measure α)

theorem Measure.right (f : α → Nat) (a : Nat) :
    p.sum (fun x => f x*a)=p.sum f*a := by
  simp only [Nat.mul_comm _ a,p.mul]

theorem Measure.squared (f u g : α → Nat) (r : Nat)
    (h : ∀ i j, 2*r*f i*f j ≤ u i*g j + g i*u j) :
    r*(p.sum f)^2 ≤ p.sum u*p.sum g := by
  have t := p.mono (fun i => p.mono (h i))
  simp only [p.add,p.mul,p.right] at t
  grind

theorem Measure.support (f u : α → Nat) (r : Nat)
    (h : ∀ i, 0 < f i → r ≤ u i) :
    r*(p.sum f)^2 ≤ p.sum u*p.sum (fun i => (f i)^2) := by
  apply p.squared
  intro i j
  by_cases e : f i=0
  · simp [e]
  by_cases q : f j=0
  · simp [q]
  have ht := Nat.mul_le_mul_left r (sq_amgm (f i) (f j))
  have hi := Nat.mul_le_mul_right ((f j)^2) (h i (by omega))
  have hj := Nat.mul_le_mul_left ((f i)^2) (h j (by omega))
  grind

theorem Measure.cubic (f u : α → Nat) (h : ∀ i, 0 < f i → 2 ≤ u i) :
    4*(p.sum f)^3 ≤ (p.sum u)^2*p.sum (fun i => (f i)^3) := by
  have e := p.support f u 2 h
  have t : 1*(p.sum (fun i => (f i)^2))^2 ≤ p.sum f*p.sum (fun i => (f i)^3) := by
    apply p.squared
    intro i j
    have := Nat.mul_le_mul_left (f i*f j) (sq_amgm (f i) (f j))
    grind
  by_cases z : p.sum f=0
  · simp [z]
  have a := Nat.mul_le_mul e e
  have b := Nat.mul_le_mul_left ((p.sum u)^2) t
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p.sum f by omega)
  grind
end

/-! Apply the second moment bound to simultaneous opening witnesses. -/

section
def sites (d : Nat) : Measure (Window d) :=
  ⟨tally,census_mono 1 1,census_add 1 1,census_mul 1 1⟩

abbrev PairSite (d : Nat) := Fin d × Fin d × Window d

def doubleSum (f : PairSite d → Nat) :=
  sumI (fun i => sumI (fun j => tally (fun v => f (i,j,v))))

def dwells (d : Nat) : Measure (PairSite d) := by
  refine ⟨doubleSum,?_,?_,?_⟩
  · intro f g h
    apply sumI_mono; intro i
    apply sumI_mono; intro j
    exact census_mono 1 1 (fun v => h (i,j,v))
  · intro f g; simp only [doubleSum,tally,census_add,sumI_add]
  intro r f; simp only [doubleSum,tally,census_mul,sumI_mul]

noncomputable def times (L : List (Box d)) (p : PairSite d) :=
  sumI (fun k => ticket L p.1 p.2.1 k p.2.2)

noncomputable def pays (L : List (Box d)) (p : PairSite d) := busy L [p.1] p.2.2

theorem times_pos (L : List (Box d)) (p : PairSite d) (hp : 0<times L p) :
    1 ≤ pays L p := by
  obtain ⟨i,j,v⟩ := p
  have ht := sumI_mono (fun k => ticket_support L i j k v)
  rw [axes_const] at ht
  change 0 < sumI (fun k => ticket L i j k v) at hp
  change 1 ≤ busy L [i] v
  by_cases he : busy L [i] v=0
  · rw [he,Nat.mul_zero] at ht; omega
  omega

theorem pays_sum (h : Double L) :
    doubleSum (pays L) ≤ d^2*mass L := by
  have e : doubleSum (pays L) ≤ sumI (fun _ : Fin d => sumI (fun _ : Fin d => mass L)) :=
    sumI_mono fun i => sumI_mono fun _ => near_mass h i
  rw [show sumI (fun _ : Fin d => mass L)=d*mass L from axes_const _ _,axes_const] at e
  grind

theorem times_sum (L : List (Box d)) :
    doubleSum (times L)=triples (loadAt L) := by
  unfold doubleSum times triples loadAt
  apply axis_eq; intro i
  apply axis_eq; intro j
  exact tally_axes (fun v k => ticket L i j k v)

theorem times_sq (L : List (Box d)) :
    doubleSum (fun p => (times L p)^2)=quads (paired L) := by
  unfold doubleSum times quads triples paired
  apply axis_eq; intro i
  apply axis_eq; intro j
  have e (v : Window d) : (sumI (fun k => ticket L i j k v))^2 =
      sumI (fun k => sumI (fun l => ticket L i j k v * ticket L i j l v)) := by
    simp only [Nat.pow_two,sumI_mul,axis_mul]
  simp only [e,tally_axes]

theorem tickets_bound (h : Double L) :
    (triples (loadAt L))^2 ≤ d^2*mass L*(145*d^3*mass L+64*d^4*haze L) := by
  have e := (dwells d).support (times L) (pays L) 1 (times_pos L)
  change 1*(doubleSum (times L))^2 ≤ doubleSum (pays L)*doubleSum (fun p => (times L p)^2) at e
  rw [Nat.one_mul,times_sum,times_sq] at e
  exact Nat.le_trans e (Nat.mul_le_mul (pays_sum h) (second_cost h))
end

end Ternary.Brant
