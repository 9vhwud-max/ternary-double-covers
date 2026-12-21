import Ternary.PrismGraph

/-! Realizing arbitrary colours on the visible tails while preserving every mark count. -/
namespace Ternary.Prism
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open scoped Classical

private def band (s : Box 5 → Side) (A : List (Box 5)) : List (Box 6) :=
  A.map (fun b => (s b,b))

def paint (c : Box 5 → Fin 3) : List (Box 6) :=
  band (fun b => .one (c b)) VaultEx.raw ++
  band (fun b => .omitOne (c b)) VaultEx.raw ++
  VaultEx.layer (.omitOne 0) VaultEx.empty ++
  VaultEx.layer (.omitOne 1) VaultEx.empty ++
  VaultEx.layer (.omitOne 2) VaultEx.empty

variable (c : Box 5 → Fin 3)

theorem paint_mem (t : Fin 3) (b : Box 5) :
    (show Box 6 from (.one t,b)) ∈ paint c ↔ b ∈ VaultEx.raw ∧ c b = t := by
  unfold paint
  constructor
  · intro m
    have no (f : Box 5 → Fin 3) (A : List (Box 5))
        (k : (show Box 6 from (.one t,b)) ∈ band (fun u => .omitOne (f u)) A) : False := by
      obtain ⟨u,_,e⟩ := List.mem_map.mp k
      have q : Side.omitOne (f u) = Side.one t := congrArg Prod.fst e
      contradiction
    rcases List.mem_append.mp m with m|m
    case inr => exact (no (fun _ => 2) VaultEx.empty m).elim
    rcases List.mem_append.mp m with m|m
    case inr => exact (no (fun _ => 1) VaultEx.empty m).elim
    rcases List.mem_append.mp m with m|m
    case inr => exact (no (fun _ => 0) VaultEx.empty m).elim
    rcases List.mem_append.mp m with m|m
    case inr => exact (no c VaultEx.raw m).elim
    obtain ⟨u,p,e⟩ := List.mem_map.mp m
    have h : u = b := congrArg Prod.snd e
    subst u;exact ⟨p,Side.one.inj (congrArg Prod.fst e)⟩
  rintro ⟨m,rfl⟩
  iterate 4 apply List.mem_append.mpr; left
  exact List.mem_map.mpr ⟨b,m,rfl⟩

theorem paint_size : (paint c).length = 281 := by
  rw [←VaultEx.size]
  have k (s) (A : List (Box 5)) : (band s A).length = A.length := List.length_map _
  have m (s) (A : List (Box 5)) : (VaultEx.layer s A).length = A.length := List.length_map _
  simp only [paint,VaultEx.L,List.length_append,k,m]

theorem paint_slice : oddSlice (paint c) 0 none = VaultEx.raw := by
  have ap (A B : List (Box 6)) : oddSlice (A++B) 0 none =
      oddSlice A 0 none ++ oddSlice B 0 none := by simp [oddSlice]
  have a (A : List (Box 5)) : oddSlice (band (fun b => .one (c b)) A) 0 none = A := by
    induction A with
    | nil => rfl
    | cons b A ih =>
      change oddSlice ((show Box 6 from (.one (c b),b)) :: band (fun u => .one (c u)) A) 0 none = _
      rcases (show c b=0 ∨ c b=1 ∨ c b=2 by omega) with e|e|e <;>
        rw [e] <;> exact congrArg (List.cons b) ih
  have z (f : Box 5 → Fin 3) (A : List (Box 5)) :
      oddSlice (band (fun b => .omitOne (f b)) A) 0 none = [] := by
    induction A with
    | nil => rfl
    | cons b A ih =>
      change oddSlice ((show Box 6 from (.omitOne (f b),b)) :: band (fun u => .omitOne (f u)) A) 0 none = _
      rcases (show f b=0 ∨ f b=1 ∨ f b=2 by omega) with e|e|e <;> rw [e] <;> exact ih
  have u (t : Fin 3) : oddSlice (VaultEx.layer (.omitOne t) VaultEx.empty) 0 none = [] :=
    z (fun _ => t) _
  simp only [paint,ap,a,z,u,List.append_nil]

theorem paint_visible : Visible (paint c) := by
  unfold Visible; rw [paint_slice]

private theorem preserve (F : Box 6 → Nat)
    (eq : ∀ (b : Box 5) (t : Fin 3),
      F (.one t,b) + F (.omitOne t,b) = F (.one 0,b) + F (.omitOne 0,b)) :
    total (paint c) F = total VaultEx.L F := by
  have a (A : List (Box 5)) :
      total (band (fun b => .one (c b)) A) F +
        total (band (fun b => .omitOne (c b)) A) F =
      total (VaultEx.layer (.one 0) A) F + total (VaultEx.layer (.omitOne 0) A) F := by
    induction A with
    | nil => rfl
    | cons b A ih =>
      change total ((show Box 6 from (.one (c b),b))::band (fun t => .one (c t)) A) F +
        total ((show Box 6 from (.omitOne (c b),b))::band (fun t => .omitOne (c t)) A) F =
        total ((show Box 6 from (.one 0,b))::VaultEx.layer (.one 0) A) F +
        total ((show Box 6 from (.omitOne 0,b))::VaultEx.layer (.omitOne 0) A) F
      rw [total_cons,total_cons,total_cons,total_cons]
      apply (Nat.add_add_add_comm _ _ _ _).trans
      apply Eq.trans _ (Nat.add_add_add_comm _ _ _ _)
      exact congr (congrArg Nat.add (eq b (c b))) ih
  have ap (A B : List (Box 6)) : total (A++B) F = total A F + total B F := by simp [total]
  simp only [paint,VaultEx.L,ap,a]

theorem paint_double : Double (paint c) := by
  intro x
  refine Eq.trans (preserve c (fun t => hit t x) ?_) (VaultEx.double x)
  intro b t
  simp only [hit,←Nat.add_mul]
  have e (k u : Fin 3) : (Side.one k).hit u + (Side.omitOne k).hit u = 1 := by
    simp [Side.hit];split <;> decide
  rw [e,e]

theorem paint_count (x : Window 6) : count (paint c) x = count VaultEx.L x := by
  apply preserve;intro b t
  have e (k : Fin 3) : overlap x.1 (.one k) * vol x.2 b % 2 +
      overlap x.1 (.omitOne k) * vol x.2 b % 2 = vol x.2 b % 2 := by
    cases x.1 with
    | none =>
      have a : ∀ k, overlap none (.one k) = 1 := by decide
      have z : ∀ k, overlap none (.omitOne k) = 2 := by decide
      rw [a,z,Nat.one_mul];omega
    | some u => simp [overlap,Side.hit];split <;> simp
  exact (e t).trans (e 0).symm

theorem paint_field (i : Fin 6) (x : Window 6) :
    field (paint c) i x = field VaultEx.L i x := by
  apply preserve;intro b t
  cases i using Fin.cases with
  | zero => simp [markAt,isPair]
  | succ i =>
    simp only [markAt,Fin.cases_succ,←Nat.add_mul]
    have e (v : Cut) (t : Fin 3) : overlap v (.one t) + overlap v (.omitOne t) =
        overlap v (.one 0) + overlap v (.omitOne 0) := by
      cases v <;> decide +revert
    rw [e]

theorem paint_five : Five (paint c) := by
  have move (i j : Fin 6) (p : Path (paint c) i j) : Path VaultEx.L i j := by
    induction p with
    | nil => exact .nil _
    | step _ v ih =>
      apply Path.step ih
      obtain ⟨x,u,o,e⟩ := v
      rw [paint_field] at o
      rw [paint_field,paint_field] at e
      exact ⟨x,u,o,e⟩
  intro i
  refine Nat.le_trans ?_ (VaultEx.bound i)
  apply sumI_mono;intro j
  unfold component
  split
  · rename_i k;rw [ite_eq_left ⟨move _ _ k.1,move _ _ k.2⟩];decide
  exact Nat.zero_le _

end Ternary.Prism
