import Ternary.ActivePairRank
import Ternary.Dispatch

/-!
# Routing to lines through zeros only

Ranks separate the strongly connected components. We split a unit of mass
among minimum-rank odd axes, discarding any axis whose entire line has
positive mass. With components of size at most five each deficient line
must be a tight, heavily contested triangle.
-/
namespace Ternary.Active.Refine
open Lower Chart
variable {d : Nat} {L : List (Box d)} {i j : Fin d}

private theorem join {k : Fin d} (h : Path L i j) (g : Path L j k) : Path L i k := by
  induction g with
  | nil => exact h
  | step _ e ih => exact .step ih e

private theorem least (L : List (Box d)) (i : Fin d) :
    ∃ j, Path L i j ∧ Path L j i ∧ ∀ t, Path L i t → Path L t i → j.val ≤ t.val := by
  suffices ∀ n, (∃ t, Path L i t ∧ Path L t i ∧ t.val = n) →
      ∃ j, Path L i j ∧ Path L j i ∧ ∀ t, Path L i t → Path L t i → j.val ≤ t.val from
    this i.val ⟨i,.nil _,.nil _,rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨j,a,b,rfl⟩
    by_cases e : ∃ t, Path L i t ∧ Path L t i ∧ t.val < j.val
    · obtain ⟨t,x,y,lt⟩ := e
      exact ih t.val lt ⟨t,x,y,rfl⟩
    exact ⟨j,a,b,fun t x y => Nat.le_of_not_lt (fun lt => e ⟨t,x,y,lt⟩)⟩

private noncomputable def rep (L : List (Box d)) (i : Fin d) :=
  Classical.choose (least L i)

private theorem prep (L : List (Box d)) (i : Fin d) :
    Path L i (rep L i) ∧ Path L (rep L i) i ∧
      ∀ t, Path L i t → Path L t i → (rep L i).val ≤ t.val :=
  Classical.choose_spec (least L i)

/-- Ancestor count, breaking ties by the first index in the component. -/
noncomputable def rank (L : List (Box d)) (i : Fin d) := depth L i * d + (rep L i).val

private theorem less (e : depth L i < depth L j) : rank L i < rank L j := by
  have := Nat.mul_le_mul_right d (show depth L i + 1 ≤ depth L j from e)
  rw [Nat.add_mul,Nat.one_mul] at this
  unfold rank; omega

theorem ordered (i j : Fin d) (e : changes L i j) : rank L i ≤ rank L j := by
  rcases Nat.eq_or_lt_of_le (depth_le i j e) with eq|lt
  · have x := depth_tie i j e eq.symm
    have y : Path L i j := .step (.nil _) e
    have p := prep L j
    have := (prep L i).2.2 _ (join y p.1) (join p.2.1 x)
    unfold rank; rw [eq]; omega
  · exact Nat.le_of_lt (less lt)

theorem same_component (e : rank L i = rank L j) : Path L i j ∧ Path L j i := by
  have eq : depth L i = depth L j := by
    rcases Nat.lt_trichotomy (depth L i) (depth L j) with lt|eq|lt
    · have := less lt; omega
    · exact eq
    · have := less lt; omega
  unfold rank at e
  rw [eq] at e
  have he : rep L i = rep L j := Fin.ext (by omega)
  have a := prep L i
  have b := prep L j
  rw [he] at a
  exact ⟨join a.1 b.2.1,join b.1 a.2.1⟩

def serves (L : List (Box d)) (i : Fin d) (c : Window d) :=
  selected L (rank L) i c ∧ ∃ u, count L (put c i u) = 0

noncomputable def vote (L : List (Box d)) (c : Window d) (i : Fin d) : Nat := by
  classical
  exact if serves L i c then 1 else 0

noncomputable def crowd (L : List (Box d)) (c : Window d) := sumI (vote L c)

theorem keep {c : Window d} (hi : serves L i c) (u : Cut) : serves L i (put c i u) := by
  obtain ⟨⟨odd,minimal⟩,v,z⟩ := hi
  refine ⟨⟨by rw [field_self]; exact odd,?_⟩,v,by rw [put_twice,z]⟩
  intro j hj
  by_cases e : field L j c % 2 = 1
  · exact minimal j e
  exact ordered i j ⟨c,u,odd,by omega⟩

theorem linked {c : Window d} (hi : serves L i c) (hj : serves L j c) :
    Path L i j ∧ Path L j i :=
  same_component (Nat.le_antisymm (hi.1.2 j hj.1.1) (hj.1.2 i hi.1.1))

def Five (L : List (Box d)) := ∀ i, sumI (component L i) ≤ 5

theorem crowd_size (w : Five L) {c : Window d} (hi : serves L i c) :
    1 ≤ crowd L c ∧ crowd L c ≤ 5 := by
  classical
  constructor
  · exact Nat.le_trans (by simp [vote,hi]) (sumI_ge (vote L c) i)
  apply Nat.le_trans _ (w i)
  apply sumI_mono
  intro j
  by_cases hj : serves L j c
  · simp [vote,hj,component,linked hi hj]
  · simp [vote,hj]

/-- A new competitor not only changes parity and can return, but has a
zero on its own transverse line at one of the competing positions. -/
noncomputable def rival (L : List (Box d)) (i : Fin d) (c : Window d) (j : Fin d) : Nat := by
  classical
  exact if Path L j i ∧ field L j c % 2 = 0 ∧ ∃ u, serves L j (put c i u) then 1 else 0

theorem competitors (c : Window d) (hi : serves L i c) :
    sumI (rival L i c) + 1 ≤ sumI (component L i) := by
  classical
  have row (j) : rival L i c j + (if j=i then 1 else 0) ≤ component L i j := by
    by_cases e : j=i
    · subst j; simp [rival,hi.1.1,component,Path.nil]
    rw [ite_eq_right e,Nat.add_zero]
    unfold rival
    split
    · next h =>
      obtain ⟨_,_,u,hu⟩ := h
      simp [component,linked (keep hi u) hu]
    · exact Nat.zero_le _
  have s := sumI_mono row
  rw [sumI_add,sumI_delta] at s
  exact s

theorem voice (c : Window d) (hi : serves L i c) (z : count L c = 0)
    (j : Fin d) : allAt i (fun x => vote L x j) c ≤
      4*vote L c j + 2*rival L i c j := by
    classical
    have one (u) : vote L (put c i u) j ≤ field L j (put c i u) % 2 := by
      by_cases h : serves L j (put c i u)
      · simp [vote,h,h.1.1]
      · simp [vote,h]
    by_cases e : ∃ u, serves L j (put c i u)
    · obtain ⟨u,hu⟩ := e
      have hl := (linked (keep hi u) hu).2
      have a := one none
      have b := one (some 0)
      have f := one (some 1)
      have g := one (some 2)
      simp only [allAt,sum4,sum3]
      by_cases odd : field L j c % 2 = 1
      · have he : rank L j = rank L i :=
          Nat.le_antisymm (hu.1.2 i (keep hi u).1.1) ((keep hi u).1.2 j hu.1.1)
        have hj : serves L j c := ⟨⟨odd,fun t ht => by rw [he]; exact hi.1.2 t ht⟩,
          axis c j,by rw [put_back,z]⟩
        rw [show vote L c j = 1 by simp [vote,hj]]
        omega
      have even : field L j c % 2 = 0 := by omega
      have rr : rival L i c j = 1 := ite_eq_left ⟨hl,even,u,hu⟩
      rw [rr]
      have ne : j ≠ i := by intro he; subst j; exact odd hi.1.1
      have hs := field_line L c j i ne
      simp only [sum3] at hs
      have hp : field L j (put c i (axis c i)) % 2 = 0 := by rw [put_back,even]
      cases hh : axis c i with
      | none => rw [hh] at hp; omega
      | some t =>
        rw [hh] at hp
        rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with e|e|e <;> subst t <;> omega
    have zero (u) : vote L (put c i u) j = 0 :=
      ite_eq_right (fun hs => e ⟨u,hs⟩)
    simp [allAt,sum4,sum3,zero]

theorem pressure (c : Window d) (hi : serves L i c) (z : count L c = 0) :
    allAt i (crowd L) c ≤ 4*crowd L c + 2*sumI (rival L i c) := by
  classical
  have hs := sumI_mono (voice c hi z)
  rw [sumI_add,sumI_mul,sumI_mul] at hs
  simpa only [allAt,sum4,sum3,sumI_add,crowd] using hs


noncomputable def pay (L : List (Box d)) (i : Fin d) (c : Window d) :=
  60 / crowd L c * vote L c i

theorem weight (w : Five L) {c : Window d} (hi : serves L i c) :
    pay L i c = 60 / crowd L c ∧ 1 ≤ crowd L c ∧ crowd L c ≤ 5 := by
  classical
  exact ⟨by simp [pay,vote,hi],crowd_size w hi⟩

/-- The four possible multisets of productive degrees off the zero. -/
def pattern (p q v : Nat) :=
  (p = 3 ∧ q = 3 ∧ v = 4) ∨ (p = 3 ∧ q = 3 ∧ v = 5) ∨
  (p = 3 ∧ q = 4 ∧ v = 4) ∨ (p = 2 ∧ q = 4 ∧ v = 5)

theorem price {p x : Nat} (h : x=60/p ∧ 1≤p ∧ p≤5) :
    (p=1 ∧ x=60) ∨ (p=2 ∧ x=30) ∨ (p=3 ∧ x=20) ∨
    (p=4 ∧ x=15) ∨ (p=5 ∧ x=12) := by
  obtain ⟨rfl,h1,h5⟩ := h
  rcases (by omega : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5) with e|e|e|e|e <;>
    subst p <;> decide

private theorem checked : ∀ i j k : Fin 5,
    let p := i.val+1
    let q := j.val+1
    let v := k.val+1
    p ≤ q → q ≤ v → p+q+v ≤ 11 → 60/p+60/q+60/v < 60 →
      pattern p q v ∧ 10 ≤ p+q+v ∧ 50 ≤ 60/p+60/q+60/v := by unfold pattern; decide

theorem harsh {p q v x y z : Nat} (hx : x=60/p ∧ 1≤p ∧ p≤5)
    (hy : y=60/q ∧ 1≤q ∧ q≤5) (hz : z=60/v ∧ 1≤v ∧ v≤5)
    (pq : p ≤ q) (qv : q ≤ v) (cap : p+q+v ≤ 11) (gap : x+y+z < 60) :
    pattern p q v ∧ 10 ≤ p+q+v ∧ 50 ≤ x+y+z := by
  obtain ⟨rfl,hp⟩ := hx
  obtain ⟨rfl,hq⟩ := hy
  obtain ⟨rfl,hv⟩ := hz
  have h := checked ⟨p-1,by omega⟩ ⟨q-1,by omega⟩ ⟨v-1,by omega⟩
  simp only [Nat.sub_add_cancel hp.1,Nat.sub_add_cancel hq.1,Nat.sub_add_cancel hv.1] at h
  exact h pq qv cap gap

def triangle (N T : Cut → Nat) : Prop :=
  ∃ a b c f, [a,b,c,f].Nodup ∧ N a = 0 ∧ N b = 2 ∧ N c = 2 ∧ N f = 2 ∧
    T a = 1 ∧ pattern (T b) (T c) (T f)

/-- A strained line has just one owner at its zero, and every other
member of the component competes productively along this single line. -/
def strained (L : List (Box d)) (i : Fin d) (c : Window d) : Prop :=
  serves L i c ∧ count L c = 0 ∧ crowd L c = 1 ∧ sumI (rival L i c) = 4 ∧
    triangle (fun u => count L (put c i u)) (fun u => crowd L (put c i u))

noncomputable def flag (L : List (Box d)) (i : Fin d) (c : Window d) : Nat := by
  classical
  exact if strained L i c then 1 else 0

private theorem sort (f : Cut → Nat) (x y z : Cut) :
    ∃ b c v, f b ≤ f c ∧ f c ≤ f v ∧
    ∀ g : Cut → Nat, g b + g c + g v = g x + g y + g z := by
  rcases Nat.le_total (f x) (f y) with le|le
  · rcases Nat.le_total (f y) (f z) with m|m
    · exact ⟨x,y,z,le,m,fun _ => rfl⟩
    rcases Nat.le_total (f x) (f z) with t|t
    · exact ⟨x,z,y,t,m,fun _ => by omega⟩
    · exact ⟨z,x,y,t,le,fun _ => by omega⟩
  rcases Nat.le_total (f x) (f z) with m|m
  · exact ⟨y,x,z,le,m,fun _ => by omega⟩
  rcases Nat.le_total (f y) (f z) with t|t
  · exact ⟨y,z,x,t,m,fun _ => by omega⟩
  · exact ⟨z,y,x,t,le,fun _ => by omega⟩


theorem arrange (f : Cut → Nat) (a : Cut) :
    ∃ b c v, f b ≤ f c ∧ f c ≤ f v ∧
    ∀ g : Cut → Nat, g a + (g b + g c + g v) = sum4 g := by
  suffices ∃ x y z, ∀ g : Cut → Nat, g a + (g x + g y + g z) = sum4 g by
    obtain ⟨x,y,z,h⟩ := this
    obtain ⟨b,c,v,p,q,e⟩ := sort f x y z
    exact ⟨b,c,v,p,q,fun g => by rw [e,h]⟩
  cases a with
  | none => exact ⟨some 0,some 1,some 2,fun _ => rfl⟩
  | some i =>
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with e|e|e <;> subst i
    · exact ⟨none,some 1,some 2,fun g => by simp only [sum4,sum3]; omega⟩
    · exact ⟨none,some 0,some 2,fun g => by simp only [sum4,sum3]; omega⟩
    · exact ⟨none,some 0,some 1,fun g => by simp only [sum4,sum3]; omega⟩

theorem unique {a b c v : Cut}
    (e : ∀ g : Cut → Nat, g a + (g b + g c + g v) = sum4 g) : [a,b,c,v].Nodup := by
  have test (u : Cut) :
      (if a=u then 1 else 0) + ((if b=u then 1 else 0) +
        (if c=u then 1 else 0) + (if v=u then 1 else 0)) = (1:Nat) := by
    rw [e (fun t => if t=u then 1 else 0)]
    cases u with
    | none => rfl
    | some i => revert i; unfold sum4 sum3; decide
  have ha := test a
  have hb := test b
  have hc := test c
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,and_true]
  grind

theorem min_pay {t x : Nat} (h : x=60/t ∧ 1≤t ∧ t≤5) :
    12 ≤ x ∧ x ≤ 60 ∧ (30 < x → t=1) := by
  have := price h
  omega

private theorem triangle_cost (N W T R F : Cut → Nat)
    (hw : ∀ u, W u=60/T u ∧ 1≤T u ∧ T u≤5)
    (hn : ∀ u, 2*N u ≤ sum4 N ∧ N u%2=0)
    (hm : sum4 N % 4=2)
    (hr : ∀ u, N u = 0 → R u ≤ 4 ∧ sum4 T ≤ 4*T u+2*R u)
    (hf : ∀ u, N u = 0 → T u = 1 → R u = 4 → triangle N T → F u = 1) :
    sum4 W ≤ sum4 (fun u => N u * W u) + 10*sum4 F := by
  by_cases bad : sum4 (fun u => N u * W u) < sum4 W
  · have ha : ∃ a, N a = 0 := by
      apply Classical.byContradiction
      intro no
      have h (u) : W u ≤ N u * W u := by
        have : N u ≠ 0 := fun e => no ⟨u,e⟩
        exact Nat.le_mul_of_pos_left (W u) (by omega)
      have := h none
      have := h (some 0)
      have := h (some 1)
      have := h (some 2)
      simp only [sum4,sum3] at bad
      omega
    obtain ⟨a,za⟩ := ha
    obtain ⟨b,c,v,p,q,e⟩ := arrange T a
    have en := e N
    rw [za] at en
    have hb := hn b
    have hc := hn c
    have hv := hn v
    have nb : 2 ≤ N b := by omega
    have nc : 2 ≤ N c := by omega
    have nv : 2 ≤ N v := by omega
    have mw := e (fun u => N u * W u)
    rw [za,Nat.zero_mul,Nat.zero_add] at mw
    have mb := Nat.mul_le_mul_right (W b) nb
    have mc := Nat.mul_le_mul_right (W c) nc
    have mv := Nat.mul_le_mul_right (W v) nv
    have u := min_pay (hw b)
    have y := min_pay (hw c)
    have z := min_pay (hw v)
    have ew := e W
    have w := min_pay (hw a)
    have ta : T a=1 := w.2.2 (by omega)
    have ar := hr a za
    have et := e T
    have cap : T b + T c + T v ≤ 11 := by omega
    obtain ⟨pat,lower,pay⟩ := harsh (hw b) (hw c) (hw v) p q cap (by omega)
    have eq (x : Cut) (hx : 2 ≤ N x) (big : N x*W x ≤ 2*W x+10) : N x = 2 := by
      have := min_pay (hw x)
      by_cases h : 3 ≤ N x
      · have := Nat.mul_le_mul_right (W x) h; omega
      omega
    have tri : triangle N T := ⟨a,b,c,v,unique e,za,eq b nb (by omega),
      eq c nc (by omega),eq v nv (by omega),ta,pat⟩
    have row := hf a za ta (by omega) tri
    have := e F
    omega
  · omega


theorem line_cost (h : Double L) (w : Five L) (i : Fin d) (c : Window d) :
    allAt i (pay L i) c ≤ allAt i (fun t => count L t * pay L i t) c +
      10*allAt i (flag L i) c := by
  classical
  by_cases hi : serves L i c
  · have odd := line_carry L c i
    rw [hi.1.1] at odd
    have hc (u : Cut) : count L (put c i u) % 4 + 2*carry L (put c i u) = 2 :=
      carry_formula h _
    have hm : allAt i (count L) c % 4 = 2 := by
      have := hc none
      have := hc (some 0)
      have := hc (some 1)
      have := hc (some 2)
      simp only [allAt,sum4,sum3] at *
      omega
    refine triangle_cost (fun u => count L (put c i u)) (fun u => pay L i (put c i u))
      (fun u => crowd L (put c i u)) (fun u => sumI (rival L i (put c i u)))
      (fun u => flag L i (put c i u)) (fun u => weight w (keep hi u)) (on_line h i c) hm ?_ ?_
    · intro u hu
      have p := pressure _ (keep hi u) hu
      have b := competitors _ (keep hi u)
      have := w i
      simp only [allAt,sum4,sum3,put_twice] at p ⊢
      omega
    intro u hu one four tri
    apply ite_eq_left
    refine ⟨keep hi u,hu,one,four,?_⟩
    simpa only [put_twice] using tri
  have zero (u : Cut) : ¬serves L i (put c i u) := by
    intro hu
    apply hi
    simpa only [put_twice,put_back] using keep hu (axis c i)
  simp [allAt,sum4,sum3,pay,vote,zero]

noncomputable def reserve (L : List (Box d)) (c : Window d) : Nat := by
  classical
  exact if ∃ i, serves L i c then 0 else 60

theorem pooled (w : Five L) (c : Window d) :
    reserve L c + sumI (fun i => pay L i c) = 60 := by
  classical
  by_cases hs : ∃ i, serves L i c
  · have zero : reserve L c = 0 := ite_eq_left hs
    obtain ⟨i,hi⟩ := hs
    unfold pay
    rw [zero,Nat.zero_add,sumI_mul]
    change 60 / crowd L c * crowd L c = 60
    have := crowd_size w hi
    rcases (by omega : crowd L c = 1 ∨ crowd L c = 2 ∨ crowd L c = 3 ∨
      crowd L c = 4 ∨ crowd L c = 5) with e|e|e|e|e <;> rw [e] <;> decide
  have zero (i : Fin d) : vote L c i = 0 := ite_eq_right (fun hi => hs ⟨i,hi⟩)
  simp [reserve,hs,pay,zero,sumI_zero]

private theorem reserve_cost (h : Double L) (c : Window d) :
    reserve L c ≤ count L c * reserve L c := by
  classical
  by_cases z : count L c = 0
  · have ho : ∃ i, field L i c % 2 = 1 := by
      apply Classical.byContradiction
      intro no
      have hf : count L c % 4 + 2*carry L c = 2 := carry_formula h _
      rw [no_field c no,z] at hf; contradiction
    obtain ⟨i,hi⟩ := choose_first (rank L) c ho
    have hs : ∃ i, serves L i c := ⟨i,⟨hi.1,fun j hj => by have := hi.2 j hj; omega⟩,
      axis c i,by rw [put_back,z]⟩
    simp [reserve,hs]
  exact Nat.le_mul_of_pos_left _ (by omega)

/-- The census is over zero windows and axes, so a strained line is counted
once, not once per position. -/
noncomputable def strainCount (L : List (Box d)) :=
  census 1 1 (fun c => sumI (fun i => flag L i c))

theorem strain_bound (h : Double L) (w : Five L) :
    6*4^d ≤ 6*(2^d * L.length) + strainCount L := by
  let P := pay L
  let Q (i : Fin d) (c : Window d) := count L c * P i c
  have row (i : Fin d) : census 1 1 (P i) ≤
      census 1 1 (Q i) + 10*census 1 1 (flag L i) := by
    have hs := census_mono 1 1 (line_cost h w i)
    rw [census_add,census_mul,average,average,average,Nat.mul_left_comm 10] at hs
    unfold Q P
    omega
  have whole := sumI_mono row
  rw [sumI_add,sumI_mul,← census_sumI 1 1 P,← census_sumI 1 1 Q,
    ← census_sumI 1 1 (flag L)] at whole
  have hs := Nat.add_le_add (census_mono 1 1 (reserve_cost h)) whole
  rw [← Nat.add_assoc,← census_add,← census_add] at hs
  have he : (fun c => reserve L c + sumI (fun i => P i c)) = fun _ => 60 := by
    funext c; exact pooled w c
  have he' : (fun c => count L c * reserve L c + sumI (fun i => Q i c)) =
      (fun c => 60 * count L c) := by
    funext c
    unfold Q P
    rw [sumI_mul,← Nat.mul_add,pooled w,Nat.mul_comm]
  rw [he,he',census_const,census_mul,census_count] at hs
  change 60*4^d ≤ 60*(2^d * L.length) + 10*strainCount L at hs
  omega

theorem strain_required (h : Double L) (w : Five L) :
    6 * 2^d * (2^d - L.length) ≤ strainCount L := by
  have hs := strain_bound h w
  have e : 4^d = 2^d * 2^d := by rw [← Nat.mul_pow]
  rw [e] at hs
  rw [Nat.mul_assoc,Nat.mul_sub]
  omega

theorem exists_strained (h : Double L) (w : Five L) (small : L.length < 2^d) :
    ∃ c i, strained L i c := by
  classical
  apply Classical.byContradiction
  intro no
  have zero (c : Window d) (i : Fin d) : flag L i c = 0 :=
    ite_eq_right (fun hs => no ⟨c,i,hs⟩)
  have z : strainCount L = 0 := by
    simp [strainCount,zero,sumI_zero,census_const]
  have hs := strain_required h w
  have p := Nat.mul_pos (Nat.mul_pos (by decide : 0<6) (Nat.pow_pos (by decide : 0<2) (n:=d)))
    (Nat.sub_pos_of_lt small)
  omega


theorem rivalry (w : Five L) {c : Window d} (s : strained L i c)
    (e : i ≠ j) (hj : Path L i j ∧ Path L j i) :
    field L j c % 2 = 0 ∧ ∃ u, serves L j (put c i u) := by
  classical
  apply Classical.byContradiction
  intro no
  have row (t) : rival L i c t + (if t=i then 1 else 0) +
      (if t=j then 1 else 0) ≤ component L i t := by
    by_cases ti : t=i
    · subst t; simp [rival,s.1.1.1,e,component,Path.nil]
    rw [ite_eq_right ti,Nat.add_zero]
    by_cases tj : t=j
    · subst t
      simp [rival,hj,component,no]
    rw [ite_eq_right tj,Nat.add_zero]
    unfold rival
    split
    · next h =>
      obtain ⟨_,_,u,hu⟩ := h
      simp [component,linked (keep s.1 u) hu]
    · exact Nat.zero_le _
  have hs := sumI_mono row
  rw [sumI_add,sumI_add,sumI_delta,sumI_delta,s.2.2.2.1] at hs
  have := w i
  omega


/-- A positive window with at most one productive axis. -/
noncomputable def single (L : List (Box d)) (c : Window d) :=
  if 0 < count L c ∧ crowd L c ≤ 1 then 1 else 0

private theorem bonus (N W S : Cut → Nat)
    (hn : ∀ u, 2*N u ≤ sum4 N ∧ N u % 2 = 0)
    (hm : sum4 N % 4 = 2)
    (hw : ∀ u, 12 ≤ W u ∧ W u ≤ 60)
    (hs : ∀ u, S u = 0 ∨ (S u = 1 ∧ W u = 60 ∧ 0 < N u))
    (ha : ∃ a, N a = 0) (hx : ∃ u, S u ≠ 0) :
    sum4 (fun u => (3+S u)*W u) ≤ 3*sum4 (fun u => N u*W u) := by
  obtain ⟨a,za⟩ := ha
  obtain ⟨b,c,v,_,_,e⟩ := arrange W a
  have en := e N
  rw [za] at en
  have hb := hn b
  have hc := hn c
  have hv := hn v
  have nb : 2 ≤ N b := by omega
  have nc : 2 ≤ N c := by omega
  have nv : 2 ≤ N v := by omega
  have receipt (u) (h : 2 ≤ N u) :
      (3+S u)*W u + 36 + 84*S u ≤ 3*(N u*W u) := by
    have := Nat.mul_le_mul_right (W u) h
    have := hw u
    rcases hs u with he|⟨he,e,_⟩ <;> rw [he] <;> omega
  have db := receipt b nb
  have dc := receipt c nc
  have dv := receipt v nv
  have sa : S a=0 := by have := hs a; omega
  have wa := hw a
  have mf := e S
  obtain ⟨x,sx⟩ := hx
  have mx : 0 < sum4 S := by
    obtain ⟨u,y,z,_,_,eq⟩ := arrange S x
    have := eq S; omega
  rw [←e,←e,sa]
  omega

private theorem bonus_line (h : Double L) (w : Five L) (i : Fin d) (c : Window d) :
    allAt i (fun t => (3+single L t) * pay L i t) c ≤
      3*allAt i (fun t => count L t * pay L i t) c + 30*allAt i (flag L i) c := by
  classical
  by_cases hi : serves L i c
  · by_cases hx : ∃ u, single L (put c i u) ≠ 0
    · have odd := line_carry L c i
      rw [hi.1.1] at odd
      have hc (u : Cut) : count L (put c i u) % 4 + 2*carry L (put c i u) = 2 :=
        carry_formula h _
      have hm : allAt i (count L) c % 4 = 2 := by
        have := hc none
        have := hc (some 0)
        have := hc (some 1)
        have := hc (some 2)
        simp only [allAt,sum4,sum3] at *
        omega
      apply Nat.le_trans _ (Nat.le_add_right _ _)
      refine bonus (fun u => count L (put c i u)) (fun u => pay L i (put c i u))
        (fun u => single L (put c i u)) (on_line h i c) hm ?_ ?_ hi.2 hx
      · intro u
        have := min_pay (weight w (keep hi u))
        exact ⟨this.1,this.2.1⟩
      intro u
      have t := weight w (keep hi u)
      unfold single
      split
      · next e =>
        have eq : crowd L (put c i u) = 1 := by omega
        exact .inr ⟨rfl,by rw [t.1,eq],e.1⟩
      · exact .inl rfl
    have zero (u) : single L (put c i u) = 0 := Classical.byContradiction (fun h => hx ⟨u,h⟩)
    have hs := line_cost h w i c
    simp only [allAt,sum4,sum3,zero,Nat.add_zero] at hs ⊢
    omega
  have zero (u : Cut) : ¬serves L i (put c i u) := by
    intro hu
    apply hi
    simpa only [put_twice,put_back] using keep hu (axis c i)
  simp [allAt,sum4,sum3,pay,vote,zero]

theorem bonus_reserve (h : Double L) (c : Window d) :
    (3+single L c)*reserve L c ≤ 3*(count L c * reserve L c) := by
  by_cases z : count L c = 0
  · have := reserve_cost h c
    rw [z,Nat.zero_mul] at this
    simp [show reserve L c = 0 by omega]
  have hn : count L c % 4 + 2*carry L c = 2 := carry_formula h c
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  unfold single; split <;> omega

/-- Even after paying 20 of the 60 units as a bonus for each positive
window with at most one productive axis, a strained line costs at most ten. -/
theorem slack_bound (h : Double L) (w : Five L) :
    6*4^d + 2*census 1 1 (single L) ≤ 6*(2^d * L.length) + strainCount L := by
  let P (i : Fin d) (c : Window d) := (3+single L c) * pay L i c
  let Q (i : Fin d) (c : Window d) := count L c * pay L i c
  have row (i : Fin d) : census 1 1 (P i) ≤
      3*census 1 1 (Q i) + 30*census 1 1 (flag L i) := by
    have hs := census_mono 1 1 (bonus_line h w i)
    rw [census_add,census_mul,census_mul,average,average,average] at hs
    unfold Q P
    omega
  have whole := sumI_mono row
  rw [sumI_add,sumI_mul,sumI_mul,← census_sumI 1 1 P,← census_sumI 1 1 Q,
    ← census_sumI 1 1 (flag L)] at whole
  have hr := census_mono 1 1 (bonus_reserve h)
  rw [census_mul] at hr
  have hs := Nat.add_le_add hr whole
  rw [← Nat.add_assoc,← Nat.mul_add,← census_add,← census_add] at hs
  have he : (fun c => (3+single L c)*reserve L c + sumI (fun i => P i c)) =
      fun c => 60 * (3+single L c) := by
    funext c
    unfold P
    rw [sumI_mul,← Nat.mul_add,pooled w,Nat.mul_comm]
  have he' : (fun c => count L c * reserve L c + sumI (fun i => Q i c)) =
      (fun c => 60 * count L c) := by
    funext c
    unfold Q
    rw [sumI_mul,← Nat.mul_add,pooled w,Nat.mul_comm]
  rw [he,he',census_mul,census_add,census_const,census_mul,census_count] at hs
  change 60*(3*4^d + census 1 1 (single L)) ≤
    3*(60*(2^d * L.length)) + 30*strainCount L at hs
  omega

theorem flag_sum (L : List (Box d)) (c : Window d) :
    sumI (fun i => flag L i c) ≤ emptyAt L c := by
  classical
  by_cases he : ∃ i, strained L i c
  · obtain ⟨i,hi⟩ := he
    rw [emptyAt,ite_eq_left hi.2.1,←hi.2.2.1]
    apply sumI_mono
    intro j
    by_cases hj : strained L j c
    · simp [flag,vote,hj,hj.1]
    · simp [flag,hj]
  have zero (i : Fin d) : flag L i c = 0 := ite_eq_right (fun e => he ⟨i,e⟩)
  simp [zero,sumI_zero]

theorem strain_le_holes (L : List (Box d)) : strainCount L ≤ holes L :=
  census_mono 1 1 (flag_sum L)

end Ternary.Active.Refine
