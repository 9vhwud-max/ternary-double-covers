import Ternary.TripodCatalogue

/-! A productive line, even a heavy one, must split the two carriers at
any light positive crossing. Apply this fact simultaneously to all four
competitors of a pure strained line. -/
namespace Ternary.Active.Refine.Foot.Offset
open Chart Lower SupportCode
variable {d : Nat} {L : List (Box d)} {x : Window d} {i j : Fin d}

private theorem no_two (f : Cut → Nat) (cap : ∀ u, 2*f u ≤ sum4 f ∧ f u % 2 = 0)
    (mod : sum4 f % 4 = 2) (a b : Cut) (ha : f a = 0) (hb : f b = 0) : a = b := by
  have := cap none; have := cap (some 0); have := cap (some 1); have := cap (some 2)
  have cuts (u : Cut) : u=none ∨ u=some 0 ∨ u=some 1 ∨ u=some 2 := by
    cases u with
    | none => simp
    | some q => simp; omega
  simp only [sum4,sum3] at *
  rcases cuts a with rfl|rfl|rfl|rfl <;> rcases cuts b with rfl|rfl|rfl|rfl <;> first | rfl | omega

theorem split_pair (h : Double L) (a : serves L i x) (p : count L x = 2) :
    ∃ b ∈ L, ∃ c ∈ L, oddHit x b = 1 ∧ oddHit x c = 1 ∧ axis b i ≠ axis c i := by
  obtain ⟨b,m,hb⟩ : ∃ b ∈ L, oddHit x b = 1 := by
    apply Classical.byContradiction; intro no
    have q : count L x ≤ total L (fun _ => 0) := by
      apply total_le; intro b m
      have z : oddHit x b ≠ 1 := fun e => no ⟨b,m,e⟩
      unfold oddHit at *; omega
    rw [total_const] at q; omega
  apply Classical.byContradiction; intro no
  have same (c) (n : c ∈ L) (hc : oddHit x c = 1) : axis b i = axis c i :=
    Classical.byContradiction (fun ne => no ⟨b,m,c,n,hb,hc,ne⟩)
  obtain ⟨R,f⟩ := remove_hits L b x i hb same
  have e := Corner.odd_parity x b i
  have cap (u) : 2*count R (put x i u) ≤ allAt i (count R) x ∧ count R (put x i u) % 2 = 0 := by
    have g := (on_line h i x u).2
    rw [f,p] at g
    exact ⟨doubled R i x u,by omega⟩
  have line := Corner.line_mod h x i
  rw [a.1.1] at line
  have rem : allAt i (count R) x % 4 = 2 := by
    simp only [allAt,sum4,sum3,f,p] at line e ⊢; omega
  obtain ⟨v,z⟩ := a.2
  have old : count R (put x i (axis x i)) = 0 := by
    have q := f (axis x i); rw [put_back,p,hb] at q; rw [put_back]; omega
  have new : count R (put x i v) = 0 := by rw [f] at z; omega
  have eq := no_two (fun u => count R (put x i u)) cap rem _ _ old new
  rw [←eq,put_back,p] at z; contradiction

theorem cross_pair (h : Double L) (p : pure L i x)
    (ij : i ≠ j) (u : Cut) (v : serves L j (put x i u)) :
    ∃ b ∈ carriers L i x, ∃ c ∈ carriers L i x, oddHit (put x i u) b = 1 ∧
      oddHit (put x i u) c = 1 ∧ axis b j ≠ axis c j := by
  cases u with
  | none =>
    rw [←p.2.1,put_back] at v
    exact False.elim (ij (p.2.2 j v.1.1).symm)
  | some u =>
    obtain ⟨b,s,c,t,hb,hc,ne⟩ := split_pair h v (Corner.pos_of_pure p u)
    exact ⟨b,carried s hb,c,carried t hc,hb,hc,ne⟩

theorem tight_line (p : pure L i x) : TightLine L i x := by
  have z : count L (put x i none) = 0 := by rw [←p.2.1,put_back,p.1.2.1]
  constructor
  · intro u
    cases u with
    | none => exact .inl z
    | some v => exact .inr (Corner.pos_of_pure p v)
  simp only [allAt,sum4,sum3,z,Corner.pos_of_pure p]

theorem canonical (p : pure L i x) {b : Box d} (m : b ∈ carriers L i x) :
    isPair (axis b i) = 1 := by
  have u := in_line (List.mem_filter.mp m).2 none
  have z := Corner.absent (List.mem_filter.mp m).1 p.1.2.1
  rw [←p.2.1,put_back,z,p.2.1] at u
  cases y : axis b i with
  | one v => simp [y,edge,overlap,Side.hit] at u; grind
  | omitOne _ => rfl

theorem three_list {T : List (Box d)} (h : T.length = 3) : ∃ b c t, T = [b,c,t] := by
  cases T with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      cases l with
      | nil => simp at h
      | cons c l =>
        cases l with
        | nil => exact ⟨a,b,c,rfl⟩
        | cons u v => simp at h

def SplitAt (T : List (Box d)) (i j : Fin d) (v : Fin 3) :=
  ∃ b ∈ T, ∃ c ∈ T, edge (axis b i) (some v) = 1 ∧
    edge (axis c i) (some v) = 1 ∧ axis b j ≠ axis c j

noncomputable def width (L : List (Box d)) (T : List (Box d)) (i : Fin d) (v : Fin 3) := by
  classical
  exact sumI fun j => if j = i ∨ SplitAt T i j v then component L i j else 0

/-- This cost uses only the three words and their component. -/
noncomputable def rate (L : List (Box d)) (T : List (Box d)) (i : Fin d) :=
  min 10 (60 - sum3 (fun v => 60 / width L T i v))

noncomputable def actual (L : List (Box d)) (i : Fin d) (x : Window d) :=
  min 10 (60 - sum3 (fun v => pay L i (put x i (some v))))

theorem width_bound (h : Double L) (p : pure L i x) (v : Fin 3) :
    crowd L (put x i (some v)) ≤ width L (carriers L i x) i v := by
  classical
  apply sumI_mono; intro j
  by_cases q : serves L j (put x i (some v))
  · have test : j=i ∨ SplitAt (carriers L i x) i j v := by
      by_cases z : j=i
      · exact .inl z
      obtain ⟨b,m,c,n,hb,hc,ne⟩ := cross_pair h p (Ne.symm z) _ q
      rw [in_line (List.mem_filter.mp m).2] at hb
      rw [in_line (List.mem_filter.mp n).2] at hc
      exact .inr ⟨b,m,c,n,hb,hc,ne⟩
    have eq := linked (keep p.1.1 (some v)) q
    simp only [test,vote,component,ite_true,eq.1,eq.2,and_self,ite_eq_left q]; exact Nat.le_refl _
  simp [vote,q]

theorem rate_bound (h : Double L) (w : Five L) (p : pure L i x) :
    actual L i x ≤ rate L (carriers L i x) i := by
  have cmp (v : Fin 3) : 60 / width L (carriers L i x) i v ≤ pay L i (put x i (some v)) := by
    have k := Refine.weight w (keep p.1.1 (some v))
    rw [k.1]
    exact Nat.div_le_div_left (width_bound h p v) k.2.1
  have := cmp 0; have := cmp 1; have := cmp 2
  simp only [actual,rate,sum3]; omega

/-- Require a pure ordinary triangle, disagreement throughout its
component, and a strictly positive nominal bill. -/
def Invoice (L T : List (Box d)) (i : Fin d) : Prop :=
  T.Sublist L ∧ ∃ b c t, T = [b,c,t] ∧
    5 ≤ sumI (spreadAxes L i b c t) ∧
    (∀ j, j ≠ i → ∃ u, edge (axis b j) u = 1 ∧ edge (axis c j) u = 1 ∧ edge (axis t j) u = 1) ∧
    (∀ e ∈ T, isPair (axis e i) = 1) ∧
    axis b i ≠ axis c i ∧ axis b i ≠ axis t i ∧ axis c i ≠ axis t i ∧ 0 < rate L T i

theorem invoice (h : Double L) (w : Five L) (p : pure L i x) (a : 0 < actual L i x) :
    Invoice L (carriers L i x) i := by
  have q := tight_line p
  obtain ⟨b,c,t,e⟩ := three_list q.three
  have spread (j) : component L i j ≤ spreadAxes L i b c t j := by
    by_cases z : Path L i j ∧ Path L j i
    · have diff : shared b c t j = 0 := by
        unfold shared; split
        · rename_i same
          by_cases ij : i=j
          · subst j; exact False.elim ((q.sides e).1 same.1)
          obtain ⟨u,s⟩ := (rivalry w p.1 ij z).2
          obtain ⟨b',hb,c',hc,_,_,ne⟩ := cross_pair h p ij u s
          have eq (u) (mu : u ∈ carriers L i x) : axis b j = axis u j := by
            rw [e] at mu
            rcases List.mem_cons.mp mu with rfl|mu
            · rfl
            rcases List.mem_cons.mp mu with rfl|mu
            · exact same.1
            rw [List.mem_singleton.mp mu]; exact same.2
          exact False.elim (ne ((eq b' hb).symm.trans (eq c' hc)))
        rfl
      simp [spreadAxes,diff]
    simp [component,z]
  have big : 5 ≤ sumI (component L i) := by
    have g := competitors x p.1.1
    rw [p.1.2.2.2.1] at g; exact g
  have d := q.sides e
  refine ⟨List.filter_sublist,b,c,t,e,Nat.le_trans big (sumI_mono spread),?_,
    fun _ m => canonical p m,d.1,d.2.1,d.2.2,Nat.lt_of_lt_of_le a (rate_bound h w p)⟩
  intro j ij
  exact ⟨axis x j,transverse (L:=L) (by simp [e]) (Ne.symm ij),
    transverse (L:=L) (by simp [e]) (Ne.symm ij),transverse (L:=L) (by simp [e]) (Ne.symm ij)⟩

end Ternary.Active.Refine.Foot.Offset
