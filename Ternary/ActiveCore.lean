import Ternary.ActiveStar

/-!
# Side rigidity of a pure strained triangle

For a pure strained line whose serving competitors have holes at
their own stars, at most one of the fifteen component sides of its
three triangle boxes is a singleton.
-/
namespace Ternary.Active.Refine
open Lower Chart SupportCode
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {c : Window d}

def aligned (L : List (Box d)) (i : Fin d) (c : Window d) :=
  ∀ u j, serves L j (put c i u) → count L (put (put c i u) j none) = 0

noncomputable def loss (L : List (Box d)) (i : Fin d) (b : Box d) (j : Fin d) :=
  component L i j * (1 - isPair (axis b j))

private theorem absent {b : Box d} (hb : b ∈ L) (hz : count L c = 0) :
    oddHit c b = 0 := by
  unfold count at hz
  induction L with
  | nil => contradiction
  | cons x l ih =>
    rw [total_cons] at hz
    rcases List.mem_cons.mp hb with e|e
    · subst x; omega
    exact ih e (by omega)

private theorem must_pair {b : Box d} (hb : b ∈ L) (hh : oddHit c b = 1)
    (hz : count L (put c j none) = 0) : isPair (axis b j) = 1 := by
  have a := absent hb hz
  obtain ⟨t,ht⟩ := factor c b j
  have h := ht (axis c j)
  rw [put_back] at h
  unfold oddHit at a hh
  rw [ht] at a
  rw [h] at hh
  cases e : axis b j with
  | omitOne x => rfl
  | one x =>
    have h1 : ∀ v, overlap none (.one v) = 1 := by decide
    rw [e,h1,Nat.one_mul] at a
    rw [Nat.mul_mod,a,Nat.mul_zero] at hh
    contradiction

private theorem tri_fill (x y z : Cut) (hx : x ≠ none) (hy : y ≠ none) (hz : z ≠ none)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∀ v : Cut, v = none ∨ v = x ∨ v = y ∨ v = z := by
  cases x <;> cases y <;> cases z <;> try contradiction
  rename_i a b t
  intro v
  cases v with
  | none => exact .inl rfl
  | some s => simp only [ne_eq,Option.some.injEq,Option.some_ne_none,false_or] at *; omega

private theorem tri_box (x y z : Cut) (hx : x ≠ none) (hy : y ≠ none) (hz : z ≠ none)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (cx : count L (put c i x) = 2) (cy : count L (put c i y) = 2)
    (cz : count L (put c i z) = 2) (cs : count L (put c i none) = 0) :
    ∃ b ∈ L, oddHit (put c i x) b = 1 ∧ oddHit (put c i y) b = 1 ∧
      oddHit (put c i z) b = 0 := by
  apply Classical.byContradiction
  intro no
  have row (b) (hb : b ∈ L) : oddHit (put c i x) b + oddHit (put c i y) b ≤
      oddHit (put c i z) b := by
    have hs := absent hb cs
    obtain ⟨t,ht⟩ := factor c b i
    have hn : ¬(oddHit (put c i x) b = 1 ∧ oddHit (put c i y) b = 1 ∧
        oddHit (put c i z) b = 0) := fun e => no ⟨b,hb,e⟩
    have hp : overlap x (axis b i) + overlap y (axis b i) + overlap z (axis b i) =
        overlap none (axis b i) := by
      suffices ∀ u v w : Fin 3, u ≠ v → u ≠ w → v ≠ w → ∀ s : Side,
          overlap (some u) s + overlap (some v) s + overlap (some w) s = overlap none s by
        cases x <;> cases y <;> cases z <;> try contradiction
        exact this _ _ _ (fun e => xy (congrArg some e)) (fun e => xz (congrArg some e))
          (fun e => yz (congrArg some e)) _
      intro u v w uv uw vw s
      cases s with
      | one a | omitOne a => revert u v w; revert a; decide
    have ee := congrArg (fun n => n*t) hp
    simp only [Nat.add_mul,← ht] at ee
    unfold oddHit at *
    omega
  have lt := total_le L _ _ row
  rw [total_plus] at lt
  unfold count at cx cy cz
  omega

theorem interior_component (w : Five L) (s : pure L i c) (a : aligned L i c)
    (ne : i ≠ j) (p : Path L i j ∧ Path L j i) : axis c j ≠ none := by
  obtain ⟨ev,u,hu⟩ := rivalry w s.1 ne p
  intro he
  have z := a u j hu
  have eq : axis (put c i u) j = none := by rw [axis_put_other _ _ _ _ ne,he]
  rw [← eq,put_back] at z
  obtain ⟨b,x,y,t,nd,hb,hx,hy,ht,_,_⟩ := s.1.2.2.2.2
  change count L (put c i x) = 2 at hx
  change count L (put c i y) = 2 at hy
  change count L (put c i t) = 2 at ht
  have st : count L (put c i none) = 0 := by rw [←s.2.1,put_back,s.1.2.1]
  have nx : x ≠ none := by intro e; subst x; omega
  have ny : y ≠ none := by intro e; subst y; omega
  have nt : t ≠ none := by intro e; subst t; omega
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  rcases tri_fill x y t nx ny nt nd.2.1.1 nd.2.1.2.1 nd.2.2.1.1 u with rfl|rfl|rfl|rfl
  · have := hu.1.1
    rw [←s.2.1,put_back,ev] at this
    contradiction
  all_goals omega

private theorem local_loss (w : Five L) (s : pure L i c) (a : aligned L i c)
    (x y z : Cut) (hx : x ≠ none) (hy : y ≠ none) (hz : z ≠ none)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {A B C : Box d} (ha : A ∈ L) (hb : B ∈ L) (hc : C ∈ L)
    (ay : oddHit (put c i y) A = 1) (az : oddHit (put c i z) A = 1)
    (bx : oddHit (put c i x) B = 1) (bz : oddHit (put c i z) B = 1)
    (cx : oddHit (put c i x) C = 1) (cy : oddHit (put c i y) C = 1) (j : Fin d) :
    loss L i A j + loss L i B j + loss L i C j +
      vote L (put c i x) j + vote L (put c i y) j + vote L (put c i z) j ≤
      2 * component L i j + (if j=i then 1 else 0) := by
  classical
  have atX (e : serves L j (put c i x)) : loss L i B j = 0 ∧ loss L i C j = 0 := by
    simp [loss,must_pair hb bx (a x j e),must_pair hc cx (a x j e)]
  have atY (e : serves L j (put c i y)) : loss L i A j = 0 ∧ loss L i C j = 0 := by
    simp [loss,must_pair ha ay (a y j e),must_pair hc cy (a y j e)]
  have atZ (e : serves L j (put c i z)) : loss L i A j = 0 ∧ loss L i B j = 0 := by
    simp [loss,must_pair ha az (a z j e),must_pair hb bz (a z j e)]
  by_cases ji : j=i
  · subst j
    have sx := keep s.1.1 x
    have sy := keep s.1.1 y
    have sz := keep s.1.1 z
    simp [vote,sx,sy,sz,(atX sx).1,(atX sx).2,(atY sy).1,component,Path.nil]
  rw [ite_eq_right ji,Nat.add_zero]
  by_cases p : Path L i j ∧ Path L j i
  · have lo (b : Box d) : loss L i b j ≤ 1 := by simp [loss,component,p]
    have := lo A; have := lo B; have := lo C
    obtain ⟨ev,u,hu⟩ := rivalry w s.1 (Ne.symm ji) p
    have one : serves L j (put c i x) ∨ serves L j (put c i y) ∨ serves L j (put c i z) := by
      rcases tri_fill x y z hx hy hz xy xz yz u with rfl|rfl|rfl|rfl
      · have := hu.1.1
        rw [←s.2.1,put_back,ev] at this
        contradiction
      · exact .inl hu
      · exact .inr (.inl hu)
      · exact .inr (.inr hu)
    have tx := field_line L c j i ji
    have st : field L j (put c i none) % 2 = 0 := by rw [←s.2.1,put_back,ev]
    have no : ¬(serves L j (put c i x) ∧ serves L j (put c i y) ∧ serves L j (put c i z)) := by
      rintro ⟨rx,ry,rz⟩
      have odd (t : Fin 3) : field L j (put c i (some t)) % 2 = 1 := by
        rcases tri_fill x y z hx hy hz xy xz yz (some t) with eq|eq|eq|eq
        · contradiction
        · rw [eq]; exact rx.1.1
        · rw [eq]; exact ry.1.1
        · rw [eq]; exact rz.1.1
      have := odd 0; have := odd 1; have := odd 2
      simp only [sum3] at tx
      omega
    rw [show component L i j = 1 by simp [component,p]]
    unfold vote
    split <;> split <;> split <;> grind
  · have no (u) : ¬serves L j (put c i u) := by
      intro e
      have ei := keep s.1.1 u
      exact p (same_component (Nat.le_antisymm (ei.1.2 j e.1.1) (e.1.2 i ei.1.1)))
    simp [loss,component,p,vote,no]

/-- Three distinct boxes on the triangle; the three losses count all
singleton sides on the component, not just sides on serving lines. -/
theorem core_triangle (w : Five L) (s : pure L i c) (a : aligned L i c) :
    ∃ A ∈ L, ∃ B ∈ L, ∃ C ∈ L, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      sumI (loss L i A) + sumI (loss L i B) + sumI (loss L i C) ≤ 1 ∧
      ∃ x y z : Cut, oddHit (put c i x) B = 1 ∧ oddHit (put c i x) C = 1 ∧
        oddHit (put c i y) A = 1 ∧ oddHit (put c i y) C = 1 ∧
        oddHit (put c i z) A = 1 ∧ oddHit (put c i z) B = 1 := by
  obtain ⟨v,x,y,z,nd,_,cx,cy,cz,_,pat⟩ := s.1.2.2.2.2
  change count L (put c i x) = 2 at cx
  change count L (put c i y) = 2 at cy
  change count L (put c i z) = 2 at cz
  have st : count L (put c i none) = 0 := by rw [←s.2.1,put_back,s.1.2.1]
  have hx : x ≠ none := by intro e; subst x; omega
  have hy : y ≠ none := by intro e; subst y; omega
  have hz : z ≠ none := by intro e; subst z; omega
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  have xy := nd.2.1.1
  have xz := nd.2.1.2.1
  have yz := nd.2.2.1.1
  obtain ⟨A,ha,ay,az,ax⟩ := tri_box y z x hy hz hx yz (Ne.symm xy) (Ne.symm xz) cy cz cx st
  obtain ⟨B,hb,bx,bz,by'⟩ := tri_box x z y hx hz hy xz xy (Ne.symm yz) cx cz cy st
  obtain ⟨C,hc,cx',cy',_⟩ := tri_box x y z hx hy hz xy xz yz cx cy cz st
  refine ⟨A,ha,B,hb,C,hc,by intro e; subst B; omega,by intro e; subst C; omega,
    by intro e; subst C; omega,?_,x,y,z,bx,cx',ay,cy',az,bz⟩
  have e := sumI_mono (local_loss w s a x y z hx hy hz xy xz yz ha hb hc ay az bx bz cx' cy')
  simp only [sumI_add,sumI_mul,sumI_delta] at e
  have m : 10 ≤ crowd L (put c i x) + crowd L (put c i y) + crowd L (put c i z) := by
    change pattern (crowd L (put c i x)) (crowd L (put c i y)) (crowd L (put c i z)) at pat
    unfold pattern at pat; omega
  unfold crowd at m
  have := w i
  omega

def fullCore (L : List (Box d)) (i : Fin d) (b : Box d) :=
  ∀ j, Path L i j ∧ Path L j i → isPair (axis b j) = 1

private theorem full_of_zero {b : Box d} (h : sumI (loss L i b) = 0) : fullCore L i b := by
  classical
  intro j p
  have e := sumI_ge (loss L i b) j
  rw [h] at e
  simp only [loss,component,ite_eq_left p,Nat.one_mul] at e
  cases eq : axis b j <;> simp [eq,isPair] at e ⊢

theorem two_full (w : Five L) (s : pure L i c) (a : aligned L i c) :
    ∃ A ∈ L, ∃ B ∈ L, A ≠ B ∧ fullCore L i A ∧ fullCore L i B ∧
      ∃ u, oddHit (put c i u) A = 1 ∧ oddHit (put c i u) B = 1 := by
  obtain ⟨A,ha,B,hb,C,hc,ab,ac,bc,h,x,y,z,bx,cx,ay,cy,az,bz⟩ := core_triangle w s a
  by_cases p : sumI (loss L i A) = 0
  · by_cases q : sumI (loss L i B) = 0
    · exact ⟨A,ha,B,hb,ab,full_of_zero p,full_of_zero q,z,az,bz⟩
    exact ⟨A,ha,C,hc,ac,full_of_zero p,full_of_zero (by omega),y,ay,cy⟩
  exact ⟨B,hb,C,hc,bc,full_of_zero (by omega),full_of_zero (by omega),x,bx,cx⟩

end Ternary.Active.Refine
