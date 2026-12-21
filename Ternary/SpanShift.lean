import Ternary.SpanKey

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
set_option synthInstance.maxSize 6000
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d} {u : Box d}
  {a : Fin 6} {M : Fin 5 → Fin 5}

def CrossBit (x : Window d) (b c t : Box d) (i : Fin d) :=
  (Ink x b c t i 1 ∧ ¬Ink x b c t i 2) ∨ (Ink x b c t i 2 ∧ ¬Ink x b c t i 1)

def Gate (x : Window d) (b c t : Box d) (f : Fin 5 → Fin d) :=
  Remote x t f ∧ CrossBit x b c t (f 2) ∧ CrossBit x b c t (f 4)

def PassAt (x : Window d) (b c t : Box d) (f : Fin 5 → Fin d) (v : Fin 5 → Fin 3) :=
  Gate x b c t f ∧ ∀ i, Mid i → Ink x b c t (f i) (v i)

private theorem coarse (s t r : Side) (u : Cut) (p : isPair s = 1) (q : isPair t = 1)
    (ne : s ≠ t) (a : edge s u = 1) (z : edge t u = 1) :
    (edge r (switch s u) = 1 ∧ edge r (switch t u) = 1 ↔ edge r u = 0 ∧ isPair r = 1) ∧
    (((edge r (switch s u) = 1 ∧ edge r (switch t u) ≠ 1) ∨
       (edge r (switch t u) = 1 ∧ edge r (switch s u) ≠ 1)) ↔
      (edge r u = 1 ∧ isPair r = 1) ∨ (edge r u = 0 ∧ isPair r = 0)) ∧
    (edge r u = 0 → isPair r = 0 → edge r none = 1) := by
  cases s <;> cases t <;> try contradiction
  cases r <;> cases u <;> decide +revert +kernel

theorem switch_test (h : Peak L x b c) (g : Gold L i x) (t : Box d) :
    (Ink x b c t i 1 ∧ Ink x b c t i 2 ↔ Both x t i) ∧
    (CrossBit x b c t i ↔ (edge (axis t i) (axis x i) = 1 ∧ isPair (axis t i) = 1) ∨
      (Deny x t i ∧ isPair (axis t i) = 0)) ∧
    (Deny x t i → isPair (axis t i) = 0 → edge (axis t i) none = 1) := by
  obtain ⟨p,q,n⟩ := h.pair.sides h.cov (step_gold g)
  exact coarse _ _ _ _ p q n (at_side h.pair.2.1 i) (at_side h.pair.2.2.1 i)

theorem ink_of_both (h : Peak L x b c) (g : Gold L i x) (m : Both x t i)
    {p : Fin 3} (e : p=1 ∨ p=2) : Ink x b c t i p := by
  have a := (switch_test h g t).1.mpr m
  rcases e with rfl|rfl <;> first | exact a.1 | exact a.2

private theorem chooseBit (e : CrossBit x b c t i) :
    ∃ a : Fin 3, (a=1 ∨ a=2) ∧ Ink x b c t i a := by
  rcases e with e|e
  · exact ⟨1,.inl rfl,e.1⟩
  exact ⟨2,.inr rfl,e.1⟩

theorem fillSpan {l m : Fin 3} (p : l=1 ∨ l=2) (q : m=1 ∨ m=2)
    (all : ∀ v, Binary v → ∃ t ∈ L, Key x t f ∧ Remote x t f ∧
      Ink x b c t (f 2) l ∧ Ink x b c t (f 4) m ∧
      ∀ i, Mid i → Ink x b c t (f i) (v i)) :
    Spans L x b c f := by
  refine ⟨hitCode l m,by unfold hitCode;split <;> split <;> decide,?_⟩
  intro v hv e
  have inv : ∀ u v i j : Fin 3, (u=1 ∨ u=2) → (v=1 ∨ v=2) → (i=1 ∨ i=2) →
      (j=1 ∨ j=2) → hitCode u v=hitCode i j → u=i ∧ v=j := by decide +kernel
  have eq := inv _ _ _ _ (hv 2) (hv 4) p q e
  obtain ⟨t,mt,k,r,a,z,n⟩ := all v hv
  refine ⟨t,mt,k,r,fun i => ?_⟩
  by_cases h : Mid i
  · exact n i h
  unfold Mid at h
  rcases (show i=2 ∨ i=4 by omega) with rfl|rfl
  · rw [eq.1];exact a
  rw [eq.2];exact z

theorem recovered (h : Peak L x b c) (w : Wheel L x b f)
    (mt : t ∈ L) (a : Gate x b c t f) (e : ∀ i, Mid i → Both x t (f i)) :
    Spans L x b c f := by
  have off (i) (no : ¬Mid i) : ¬Both x t (f i) := by
    intro g
    have two := (switch_test h (w.gold i) t).1.mpr g
    have u : CrossBit x b c t (f i) := by
      unfold Mid at no
      rcases (show i=2 ∨ i=4 by omega) with rfl|rfl
      · exact a.2.1
      exact a.2.2
    rcases u with z|z
    · exact z.2 two.2
    exact z.2 two.1
  have k : Key x t f := ⟨fun i m => (e i m).1,off,.inr e⟩
  obtain ⟨l,p,v⟩ := chooseBit a.2.1
  obtain ⟨m,q,r⟩ := chooseBit a.2.2
  exact fillSpan p q (fun _ hv => ⟨t,mt,k,a.1,v,r,
    fun i hi => ink_of_both h (w.gold i) (e i hi) (hv i)⟩)

theorem opposites (h : Peak L x b c) (w : Wheel L x b f) (mt : t ∈ L)
    (a : PassAt x b c t f (fun _ => 1)) (z : PassAt x b c t f (fun _ => 2)) :
    Spans L x b c f :=
  recovered h w mt a.1 (fun i m => (switch_test h (w.gold i) t).1.mp ⟨a.2 i m,z.2 i m⟩)

def Aligned (x : Window d) (b c t u : Box d) (f : Fin 5 → Fin d) :=
  ∀ i : Fin 5, i=2 ∨ i=4 → ∃ v : Fin 3, (v=1 ∨ v=2) ∧
    Ink x b c t (f i) v ∧ Ink x b c u (f i) v

/-- The twins need not have identical exterior sides as physical sets;
only one shared ordinary alternative is required on each exterior. -/
theorem glued (h : Peak L x b c) (w : Wheel L x b f) (mt : t ∈ L) (mu : u ∈ L)
    (kt : Skip x t (f 0) (f 1) (f 3)) (ku : Skip x u (f 0) (f 1) (f 3))
    (a : Remote x t f) (z : Remote x u f) (d : Aligned x b c t u f)
    (j : Fin 5) (p : Ink x b c t (f j) 1) (q : Ink x b c u (f j) 2)
    (rest : ∀ i, Mid i → i ≠ j → isPair (axis t (f i)) = 1 ∧ isPair (axis u (f i)) = 1) :
    Spans L x b c f := by
  obtain ⟨l,pl,tl,ul⟩ := d 2 (.inl rfl)
  obtain ⟨m,pm,tm,um⟩ := d 4 (.inr rfl)
  apply fillSpan (L:=L) (x:=x) (b:=b) (c:=c) (f:=f) pl pm
  have it := exactKey w kt
  have iu := exactKey w ku
  intro v hv
  rcases hv j with e|e
  · refine ⟨t,mt,it,a,tl,tm,?_⟩
    intro i hi;by_cases eq : i=j
    · rw [eq,e];exact p
    exact ink_of_both h (w.gold i) ⟨it.on3 i hi,(rest i hi eq).1⟩ (hv i)
  refine ⟨u,mu,iu,z,ul,um,?_⟩
  intro i hi;by_cases eq : i=j
  · rw [eq,e];exact q
  exact ink_of_both h (w.gold i) ⟨iu.on3 i hi,(rest i hi eq).2⟩ (hv i)

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
