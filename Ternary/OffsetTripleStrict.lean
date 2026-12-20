import Ternary.OffsetTriple
import Ternary.RealMixed
import Ternary.Layers

/-! The volume identity forces a reserve even at equality in the catalogue bound. -/
namespace Ternary.Active.Refine.Foot.Offset
open Chart Lower Mixed SupportCode
variable {d : Nat} {L : List (Box d)}

private theorem thin (h : Double L) : ∃ b ∈ L, pairs b ≤ 1 := by
  apply Classical.byContradiction
  intro no
  have div (M : List (Box d)) (p : ∀ b ∈ M, 2 ≤ pairs b) :
      total M (fun b => 2^pairs b) % 4 = 0 := by
    induction M with
    | nil => rfl
    | cons b M ih =>
      have e := p b (by simp)
      have t := ih fun b m => p b (List.mem_cons_of_mem _ m)
      rw [total_cons,show pairs b = 2+(pairs b-2) by omega,Nat.pow_add,show 2^2=4 by decide]
      omega
  have odd (k : Nat) : 3^k % 2 = 1 := by
    induction k with
    | zero => rfl
    | succ n ih => rw [Nat.pow_succ]; omega
  have v := div L (fun b m => Nat.le_of_not_lt (fun z => no ⟨b,m,Nat.le_of_lt_succ z⟩))
  rw [Chart.volume h] at v; have := odd d; omega

private theorem inhabited_point (b : Box d) : ∃ p, vol (pointWindow p) b = 1 := by
  induction d with
  | zero => exact ⟨(),rfl⟩
  | succ n ih =>
    obtain ⟨p,h⟩ := ih b.2
    have yes : ∀ s : Side, ∃ a, s.hit a = 1 := by
      intro s
      cases s with
      | one v | omitOne v => revert v; decide
    obtain ⟨v,hv⟩ := yes b.1
    refine ⟨(v,p),?_⟩
    change b.1.hit v * vol (pointWindow p) b.2 = 1
    rw [h,hv]

private theorem fixed (p : Point d) (i : Fin d) (v : Fin 3) :
    ∃ q, put (pointWindow p) i (some v) = pointWindow q := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ⟨(v,p.2),rfl⟩
    | succ i =>
      obtain ⟨q,e⟩ := ih p.2 i
      exact ⟨(p.1,q),congrArg (fun x => (some p.1,x)) e⟩

private theorem small (h : Double L) {b : Box d} (m : b ∈ L) {p : Point d}
    (a : oddHit (pointWindow p) b = 1) : crowd L (pointWindow p) ≤ pairs b := by
  classical
  rw [← sumI_pairs]
  apply sumI_mono
  intro i
  by_cases q : serves L i (pointWindow p)
  · obtain ⟨u,z⟩ := q.2
    cases u with
    | some v =>
      obtain ⟨r,f⟩ := fixed p i v
      rw [f,point_count,h] at z; contradiction
    | none =>
      have ma := carried (x:=pointWindow p) (i:=i) (u:=axis (pointWindow p) i)
        m (by rw [put_back,a])
      have o := in_line (List.mem_filter.mp ma).2 none
      rw [Corner.absent m z] at o
      cases y : axis b i with
      | one v => simp [y,edge,overlap,Side.hit] at o; grind
      | omitOne v => simp [vote,q,isPair]
  simp [vote,q]

private theorem census_entry (f : Window d → Nat) (x : Window d) :
    f x ≤ census 1 1 f := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨u,x⟩ := x
    rw [census]
    apply Nat.le_trans _ (ih _ x)
    simp only [Nat.one_mul]
    have cs : ∀ a : Cut, a = none ∨ a = some 0 ∨ a = some 1 ∨ a = some 2 := by
      intro a; cases a with
      | none => exact .inl rfl
      | some v => simp; omega
    rcases cs u with rfl|rfl|rfl|rfl <;> omega

theorem compulsory (h : Double L) : 1 ≤ census 1 1 (single L) := by
  obtain ⟨b,m,e⟩ := thin h
  obtain ⟨p,a⟩ := inhabited_point b
  have u := Nat.le_trans (small h m (p:=p) (by rw [oddHit,a])) e
  apply Nat.le_trans _ (census_entry _ (pointWindow p))
  simp [single,point_count,h p,u]

theorem strict_priced (h : Double L) (w : Five L) (C : List (List (Box d)))
    (q : List (Box d) → Nat) (full : Quoted L C q) :
    1920*2^d < total C q + 1920*L.length := by
  have b := priced h w C q full
  have s := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_left_comm _ 1920,←Nat.mul_pow,show 2*2=4 by decide,
    Nat.mul_add,Nat.mul_left_comm _ 1920]
  omega

theorem strict_scarcity (h : Double L) (w : Five L) (C : List (List (Box d)))
    (full : ∀ T i, Invoice L T i → T ∈ C) :
    192*2^d < C.length + 192*L.length := by
  have b := strict_priced h w C (fun _ => 10)
    (fun T i e => ⟨full T i e, Nat.min_le_left _ _⟩)
  rw [total_const] at b; omega

theorem cheap (h : Double L) (w : Five L) (C : List (List (Box d)))
    (q : List (Box d) → Nat) (full : Quoted L C q) (cost : total C q ≤ 1920) :
    2^d ≤ L.length := by
  have := strict_priced h w C q full; omega

theorem few (h : Double L) (w : Five L) (C : List (List (Box d)))
    (full : ∀ T i, Invoice L T i → T ∈ C) (size : C.length ≤ 192) :
    2^d ≤ L.length := by
  have := strict_scarcity h w C full; omega

end Ternary.Active.Refine.Foot.Offset
