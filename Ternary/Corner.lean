import Ternary.ActiveCore
import Ternary.Crossing

/-!
# Crossings with two parallel pure lines

The four coordinates of a line may be reordered, with the star first.
Two pure holes on a transverse line identify the remaining two entries
box by box and field by field. Opposite choices of the two transverse
holes then force a strict increase at both unused corners.
-/
namespace Ternary.Active.Refine.Corner
open Lower Chart SupportCode
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {c : Window d}
  {x y z a b r : Fin 3}

/-- The three letters, in some order. -/
def Triple (x y z : Fin 3) := x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem reorder (t : Triple x y z) (F : Cut → Nat) :
    sum4 F = F none + F (some x) + F (some y) + F (some z) := by
  unfold Triple at t
  have e : (x=0 ∧ y=1 ∧ z=2) ∨ (x=0 ∧ y=2 ∧ z=1) ∨
           (x=1 ∧ y=0 ∧ z=2) ∨ (x=1 ∧ y=2 ∧ z=0) ∨
           (x=2 ∧ y=0 ∧ z=1) ∨ (x=2 ∧ y=1 ∧ z=0) := by omega
  rcases e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp only [sum4,sum3] <;> omega

/-- Parameterize a genuine coordinate plane independently of the base point. -/
structure Grid (i j : Fin d) where
  cell : Cut → Cut → Window d
  apart : i ≠ j
  row : ∀ u v w, put (cell u v) i w = cell w v
  col : ∀ u v w, put (cell u v) j w = cell u w

def plane (c : Window d) (e : i ≠ j) : Grid i j where
  cell u v := put (put c i u) j v
  apart := e
  row u v w := by rw [put_comm _ j i _ _ (Ne.symm e),put_twice]
  col u v w := put_twice _ _ _ _

variable {g : Grid i j}

theorem absent {B : Box d} (m : B ∈ L) (hz : count L c = 0) :
    oddHit c B = 0 := by
  unfold count at hz
  induction L with
  | nil => contradiction
  | cons A K ih =>
    rw [total_cons] at hz
    rcases List.mem_cons.mp m with e|e
    · subst A; omega
    exact ih e (by omega)

theorem odd_parity (c : Window d) (B : Box d) (j : Fin d) :
    allAt j (fun q => oddHit q B) c % 2 = 0 := by
  obtain ⟨n,hn⟩ := factor c B j
  simp only [allAt,sum4,sum3,oddHit,hn,overlap,Nat.add_mul]
  omega

private theorem remove_two (t : Triple x y z) (f : Cut → Nat)
    (hs : sum4 f % 2 = 0) (he : f (some x) % 2 = f (some y) % 2) :
    f none % 2 = f (some z) % 2 := by
  rw [reorder t] at hs
  omega

private theorem transfer (t : Triple x y z) (f : Cut → Nat)
    (hs : sum4 f % 2 = 0) (ha : f (some x) = 0) (hb : f (some y) = 0)
    (lo : f none ≤ 1) (hi : f (some z) ≤ 1) : f none = f (some z) := by
  have := remove_two t f hs (by omega)
  omega

theorem line_mod (h : Double L) (c : Window d) (i : Fin d) :
    allAt i (count L) c % 4 = 2 * (field L i c % 2) := by
  have e := line_carry L c i
  have hc (u : Cut) : count L (put c i u) % 4 + 2 * carry L (put c i u) = 2 :=
    carry_formula h _
  have := hc none; have := hc (some 0); have := hc (some 1); have := hc (some 2)
  simp only [allAt,sum4,sum3] at *
  omega

theorem pos_of_pure (s : pure L i c) (v : Fin 3) : count L (put c i (some v)) = 2 := by
  obtain ⟨k,p,q,t,nd,_,hp,hq,ht,_,_⟩ := s.1.2.2.2.2
  change count L (put c i p) = 2 at hp
  change count L (put c i q) = 2 at hq
  change count L (put c i t) = 2 at ht
  have z : count L (put c i none) = 0 := by rw [←s.2.1,put_back,s.1.2.1]
  have np : p ≠ none := by intro e; subst p; omega
  have nq : q ≠ none := by intro e; subst q; omega
  have nt : t ≠ none := by intro e; subst t; omega
  have e : some v = p ∨ some v = q ∨ some v = t := by
    cases p <;> cases q <;> cases t <;> try contradiction
    simp only [List.nodup_cons,List.mem_cons,not_or,Option.some.injEq] at nd
    simp only [Option.some.injEq]
    omega
  rcases e with e|e|e <;> rw [e] <;> assumption

/-- A folded edge: both surviving windows have the very same odd-hit
occurrences and the same parities even on the transverse projections. -/
structure Twins (L : List (Box d)) (p q : Window d) : Prop where
  hits : ∀ B ∈ L, oddHit p B = oddHit q B
  bits : ∀ k, field L k p % 2 = field L k q % 2

theorem Twins.mass {p q : Window d} (e : Twins L p q) : count L p = count L q :=
  Nat.le_antisymm (total_le _ _ _ fun B h => Nat.le_of_eq (e.hits B h))
    (total_le _ _ _ fun B h => Nat.le_of_eq (e.hits B h).symm)

theorem twins (t : Triple a b r) (u : pure L i (g.cell none (some a)))
    (v : pure L i (g.cell none (some b))) :
    Twins L (g.cell none none) (g.cell none (some r)) := by
  constructor
  · intro B m
    have hp := odd_parity (g.cell none none) B j
    simp only [allAt,g.col] at hp
    exact transfer t (fun q => oddHit (g.cell none q) B) hp
      (absent m u.1.2.1) (absent m v.1.2.1)
      (Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide : 0<2)))
      (Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide : 0<2)))
  intro k
  by_cases kj : k = j
  · subst k
    have e := field_self L (g.cell none none) j (some r)
    rw [g.col] at e
    rw [e]
  have hp := field_line L (g.cell none none) k j kj
  simp only [g.col] at hp
  apply remove_two t (fun q => field L k (g.cell none q)) (by simp only [sum4,hp]; omega)
  by_cases ki : k = i
  · subst k; rw [u.1.1.1.1,v.1.1.1.1]
  have ne : field L k (g.cell none (some a)) % 2 ≠ 1 := fun e => ki (u.2.2 k e)
  have nf : field L k (g.cell none (some b)) % 2 ≠ 1 := fun e => ki (v.2.2 k e)
  omega

private theorem silent (h : Double L) (s : intense L j c) (z : count L c = 0)
    (ne : i ≠ j) (rankEq : rank L i = rank L j) : field L i c % 2 = 0 := by
  classical
  have one := unique_one h z s
  suffices field L i c % 2 ≠ 1 by omega
  intro odd
  have vi : serves L i c := ⟨⟨odd,fun k hk => by rw [rankEq]; exact s.1.1.2 k hk⟩,
    axis c i,by rw [put_back,z]⟩
  have p (k) : (if k=i then 1 else 0) + (if k=j then 1 else 0) ≤ vote L c k := by
    by_cases e : k=i
    · subst k; simp [ne,vote,vi]
    by_cases f : k=j
    · subst k; simp [Ne.symm ne,vote,s.1]
    simp [e,f]
  have := sumI_mono p
  rw [sumI_add,sumI_delta,sumI_delta] at this
  unfold crowd at one
  omega

theorem muted (h : Double L) (u : pure L i (g.cell none (some a)))
    (s : intense L j (g.cell (some x) r')) (z : count L (g.cell (some x) r') = 0) :
    field L i (g.cell none r') % 2 = 0 := by
  have ri := keep u.1.1 (some x)
  have rj := keep s.1 (some a)
  rw [g.row] at ri
  rw [g.col] at rj
  have eq := Nat.le_antisymm (ri.1.2 j rj.1.1) (rj.1.2 i ri.1.1)
  have e := silent h s z g.apart eq
  have p := field_self L (g.cell none r') i (some x)
  rw [g.row] at p
  rw [p] at e
  exact e

private theorem cross_mod (h : Double L) (t : Triple a b r)
    (u : pure L i (g.cell none (some a))) (v : pure L i (g.cell none (some b)))
    (e : field L j (g.cell (some x) r') % 2 = 1) :
    (count L (g.cell (some x) none) + count L (g.cell (some x) (some r))) % 4 = 2 := by
  have m := line_mod h (g.cell (some x) r') j
  have p := pos_of_pure u x
  have q := pos_of_pure v x
  rw [g.row] at p q
  simp only [allAt,g.col,reorder t,e] at m
  omega


/-- If a box hits both positions on an edge, those letters can be
exchanged wherever the other coordinates are cut. -/
private theorem equal_side {B : Box d} {u v : Cut} (c : Window d)
    (p : oddHit (put c i u) B = 1) (q : oddHit (put c i v) B = 1) :
    overlap u (axis B i) = overlap v (axis B i) := by
  obtain ⟨t,ht⟩ := factor c B i
  unfold oddHit at p q
  rw [ht] at p q
  rcases overlap_cases u (axis B i) with e|e|e <;>
    rcases overlap_cases v (axis B i) with f|f|f <;> rw [e] at p <;> rw [f] at q <;> omega

theorem paired_cols {B : Box d} {u v t : Cut}
    (a : oddHit (g.cell u t) B = 1) (b : oddHit (g.cell v t) B = 1) (w : Cut) :
    oddHit (g.cell u w) B = oddHit (g.cell v w) B := by
  have e := equal_side (i:=i) (B:=B) (u:=u) (v:=v) (g.cell none t)
    (by rw [g.row]; exact a) (by rw [g.row]; exact b)
  obtain ⟨n,hn⟩ := factor (g.cell none w) B i
  simp only [g.row] at hn
  unfold oddHit; rw [hn,hn,e]

private theorem paired_rows {B : Box d} {u v t : Cut}
    (a : oddHit (g.cell t u) B = 1) (b : oddHit (g.cell t v) B = 1) (w : Cut) :
    oddHit (g.cell w u) B = oddHit (g.cell w v) B := by
  have e := equal_side (i:=j) (B:=B) (u:=u) (v:=v) (g.cell t none)
    (by rw [g.col]; exact a) (by rw [g.col]; exact b)
  obtain ⟨n,hn⟩ := factor (g.cell w none) B j
  simp only [g.col] at hn
  unfold oddHit; rw [hn,hn,e]

/-- A double-star hit is inherited at both remaining corners,
even if the two column holes are at different positions. -/
private theorem inherited (t : Triple x y z)
    (e : Twins L (g.cell none none) (g.cell none (some r)))
    (hx : count L (g.cell (some x) none) = 0)
    (hy : count L (g.cell (some y) none) = 0 ∨ count L (g.cell (some y) (some r)) = 0)
    {B : Box d} (m : B ∈ L) (p : oddHit (g.cell none none) B = 1) :
    oddHit (g.cell (some z) none) B = 1 ∧ oddHit (g.cell (some z) (some r)) B = 1 ∧
    oddHit (g.cell (some x) (some r)) B = 0 ∧ oddHit (g.cell (some y) (some r)) B = 0 := by
  have q : oddHit (g.cell none (some r)) B = 1 := by rw [←e.hits B m,p]
  have same := paired_rows p q
  have ax := absent m hx
  have ay : oddHit (g.cell (some y) none) B = 0 := by
    rcases hy with h|h
    · exact absent m h
    rw [same]; exact absent m h
  have hp := odd_parity (g.cell none none) B i
  simp only [allAt,g.row] at hp
  have eq := transfer t (fun u => oddHit (g.cell u none) B) hp ax ay
    (by rw [p]; decide) (Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide : 0<2)))
  rw [←same,←same,←same]
  exact ⟨eq.symm.trans p,eq.symm.trans p,ax,ay⟩

/-- Mixed choice of star and ordinary letter for the two transverse
holes: both unused corners have at least two more odd hits. -/
theorem mixed (h : Double L) (t : Triple x y z) (s : Triple a b r)
    (u : pure L i (g.cell none (some a))) (v : pure L i (g.cell none (some b)))
    (hx : count L (g.cell (some x) none) = 0)
    (hy : count L (g.cell (some y) (some r)) = 0)
    (ix : intense L j (g.cell (some x) none))
    (iy : intense L j (g.cell (some y) (some r))) :
    count L (g.cell none none) + 2 ≤ count L (g.cell (some z) none) ∧
    count L (g.cell none none) + 2 ≤ count L (g.cell (some z) (some r)) := by
  have e := twins s u v
  have incl (B : Box d) (m : B ∈ L) :
      oddHit (g.cell none none) B ≤ oddHit (g.cell (some z) none) B ∧
      oddHit (g.cell none none) B ≤ oddHit (g.cell (some z) (some r)) B := by
    by_cases p : oddHit (g.cell none none) B = 1
    · have r := inherited t e hx (.inr hy) m p
      rw [p,r.1,r.2.1]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    have : oddHit (g.cell none none) B < 2 := Nat.mod_lt _ (by decide)
    omega
  have lo : count L (g.cell none none) ≤ count L (g.cell (some z) none) :=
    total_le _ _ _ fun B m => (incl B m).1
  have hi : count L (g.cell none none) ≤ count L (g.cell (some z) (some r)) :=
    total_le _ _ _ fun B m => (incl B m).2
  have sx := muted h u ix hx
  have sy := muted h u iy hy
  have mx := cross_mod h s u v ix.1.1.1
  have my := cross_mod h s u v iy.1.1.1
  have f := line_mod h (g.cell none none) i
  have q := line_mod h (g.cell none (some r)) i
  simp only [allAt,g.row,reorder t,sx,sy] at f q
  have he := e.mass
  have even := (on_line h i (g.cell none none) none).2
  rw [g.row] at even
  omega


private theorem tallied (L : List (Box d)) {f q : Box d → Nat}
    (e : ∀ B ∈ L, f B = q B) : total L f = total L q :=
  Nat.le_antisymm (total_le L f q fun b h => Nat.le_of_eq (e b h))
    (total_le L q f fun b h => Nat.le_of_eq (e b h).symm)

private theorem linear (t : Triple x y z) (c : Window d) (B : Box d) (i : Fin d)
    (h : oddHit (put c i none) B = 1 →
      oddHit (put c i (some x)) B = 0 ∧ oddHit (put c i (some y)) B = 0) :
    oddHit (put c i (some x)) B + oddHit (put c i (some y)) B + oddHit (put c i none) B =
      oddHit (put c i (some z)) B +
      2 * (if oddHit (put c i (some x)) B = 1 ∧ oddHit (put c i (some y)) B = 1 then 1 else 0) := by
  have e := odd_parity c B i
  have up : allAt i (fun p => oddHit p B) c ≤ 2 := by
    obtain ⟨n,hn⟩ := factor c B i
    simp only [allAt,sum4,sum3,oddHit,hn]
    cases axis B i with
    | one v | omitOne v =>
      rcases (by omega : v=0 ∨ v=1 ∨ v=2) with rfl|rfl|rfl <;>
        simp [overlap,Side.hit] <;> omega
  simp only [allAt,reorder t] at e up
  unfold oddHit at *
  split <;> omega

private def bridge (g : Grid i j) (x y : Fin 3) (u : Cut) (B : Box d) :=
  if oddHit (g.cell (some x) u) B = 1 ∧ oddHit (g.cell (some y) u) B = 1 then 1 else 0

def full (g : Grid i j) (x y a b : Fin 3) (B : Box d) :=
  if bridge g x y (some a) B = 1 ∧ bridge g x y (some b) B = 1 then 1 else 0

private theorem meet (s : Triple a b r) (hx : count L (g.cell (some x) none) = 0)
    (y : Fin 3) (B : Box d) (m : B ∈ L) :
    bridge g x y (some a) B + bridge g x y (some b) B =
    bridge g x y (some r) B + 2 * full g x y a b B := by
  by_cases someHit : ∃ w, bridge g x y w B = 1
  · obtain ⟨w,hw⟩ := someHit
    simp only [bridge,ite_eq_left_iff] at hw
    have hit : oddHit (g.cell (some x) w) B = 1 ∧ oddHit (g.cell (some y) w) B = 1 := by
      grind
    have eq (v) : bridge g x y v B = oddHit (g.cell (some x) v) B := by
      unfold bridge
      rw [←paired_cols hit.1 hit.2]
      unfold oddHit
      split <;> omega
    have hz := absent m hx
    have e := linear s (g.cell (some x) none) B j (by rw [g.col,hz]; intro e; contradiction)
    simp only [g.col,hz,Nat.add_zero] at e
    simp only [full,eq]
    exact e
  have z (v) : bridge g x y v B = 0 := by
    have ne : bridge g x y v B ≠ 1 := fun e => someHit ⟨v,e⟩
    unfold bridge at *
    split <;> simp_all
  simp [full,z]

private theorem row_count (t : Triple x y z) (v : Cut)
    (h : ∀ B ∈ L, oddHit (g.cell none v) B = 1 →
      oddHit (g.cell (some x) v) B = 0 ∧ oddHit (g.cell (some y) v) B = 0) :
    count L (g.cell (some x) v) + count L (g.cell (some y) v) + count L (g.cell none v) =
      count L (g.cell (some z) v) + 2 * total L (bridge g x y v) := by
  simp only [count,←total_plus,←total_scale]
  apply tallied
  intro B m
  have e := linear t (g.cell none v) B i (by simpa only [g.row] using h B m)
  simpa only [g.row,bridge] using e

/-- Exact charge at the unused ordinary corner. All four crossing
lines now have pure star holes. Each box spanning the full active
square adds exactly four to its mass above the double-star mass. -/
theorem square (t : Triple x y z) (s : Triple a b r)
    (u : pure L i (g.cell none (some a))) (v : pure L i (g.cell none (some b)))
    (p : pure L j (g.cell (some x) none)) (q : pure L j (g.cell (some y) none)) :
    count L (g.cell (some z) (some r)) =
      count L (g.cell none none) + 4 * total L (full g x y a b) ∧
    total L (full g x y a b) ≤ 1 := by
  have e := twins s u v
  have f := tallied L (meet s p.1.2.1 y)
  rw [total_plus,total_plus,total_scale] at f
  have simple (w : Fin 3) (h : pure L i (g.cell none (some w))) :
      total L (bridge g x y (some w)) = 1 := by
    have h0 := h.1.2.1
    have k := row_count (L:=L) (g:=g) t (some w) (by
      intro B m; rw [absent m h0]; intro eq; contradiction)
    have ex := pos_of_pure h x
    have ey := pos_of_pure h y
    have ez := pos_of_pure h z
    rw [g.row] at ex ey ez
    omega
  have := simple a u
  have := simple b v
  have k := row_count (L:=L) (g:=g) t (some r) (by
    intro B m h
    rw [←e.hits B m] at h
    exact (inherited t e p.1.2.1 (.inl q.1.2.1) m h).2.2)
  have ex := pos_of_pure p r
  have ey := pos_of_pure q r
  rw [g.col] at ex ey
  have := e.mass
  omega

end Ternary.Active.Refine.Corner
