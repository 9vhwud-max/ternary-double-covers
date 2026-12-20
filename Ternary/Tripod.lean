import Ternary.TripodTrace
import Ternary.TripodPressure

/-! In a deficient island with at most five coordinates per component,
at least six assigned holes have nonrepeating physical triples. -/
namespace Ternary.Active.Refine.Foot
open Lower Chart SupportCode
variable {d : Nat} {L : List (Box d)} {K U : Window d → Nat}
  {M : Fin d → Window d → Nat} {x y : Window d} {i j : Fin d}

theorem TightLine.split_pair (a : TightLine L i x) (p : count L x = 2) :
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
  have lo : 1 ≤ allAt i (fun v => oddHit v b) x := by
    obtain ⟨_,_,_,_,_,r⟩ := arrange (fun _ => 0) (axis x i)
    rw [allAt,←r,put_back]; omega
  have sum : 2 * allAt i (fun v => oddHit v b) x + allAt i (count R) x = 6 := by
    have z := a.six
    simp only [allAt,sum4,sum3,f,p] at z ⊢
    omega
  have small : allAt i (count R) x = 2 := by omega
  have nil (v) : count R (put x i v) = 0 := by
    have h := doubled R i x v
    have g := a.mass v
    rw [f,p] at g
    omega
  simp [allAt,sum4,sum3,nil] at small

theorem Runs.triangle (h : Double L) (r : Runs L K M)
    (mass : ∀ v, K v = 1 → count L v = 0 ∨ count L v = 2)
    (nz : allAt i (M i) x ≠ 0) : TightLine L i x := by
  have m (u) : count L (put x i u) = 0 ∨ count L (put x i u) = 2 := by
    apply mass
    apply (r.line i _ _).2
    simpa only [allAt,sum4,sum3,put_twice] using nz
  have e := (r.line i x nz).1
  have eq (u) : count L (put x i u) + 2*emptyAt L (put x i u) = 2 := by
    rcases m u with v|v <;> simp [emptyAt,v]
  refine ⟨m,?_⟩
  have b := odd_unique h i x e.1.1
  obtain ⟨v,z⟩ := e.2
  obtain ⟨t,w,y,_,_,ord⟩ := arrange (fun _ => 0) v
  unfold allAt at b ⊢
  rw [←ord] at b ⊢
  rw [show emptyAt L (put x i v) = 1 by simp [emptyAt,z]] at b
  have := eq t; have := eq w; have := eq y
  omega

/-- A transverse contact forbids all three sides from agreeing there. -/
theorem contact (h : Double L) (r : Runs L K M)
    (mass : ∀ v, K v = 1 → count L v = 0 ∨ count L v = 2)
    (m : M i x ≠ 0) (ij : i ≠ j) (q : seen M i j x ≠ 0) :
    ∃ b ∈ carriers L i x, ∃ c ∈ carriers L i x, axis b j ≠ axis c j := by
  obtain ⟨u,v⟩ := meeting q
  have k := r.stays i x m
  have e : allAt i (M i) (put x i u) ≠ 0 := by
    have n := r.own h x ((r.grid h).marked i x m) i
    have a : allAt i (M i) (put x i u) = allAt i (M i) x := by simp [allAt,sum4,sum3,put_twice]
    rw [a,n]; exact m
  have pos : count L (put x i u) = 2 := by
    rcases mass _ (k.2 u) with z|z
    · have := (r.grid h).one i j ij _ z
      omega
    exact z
  obtain ⟨b,mb,c,mc,hb,hc,ne⟩ := (r.triangle h mass v).split_pair pos
  exact ⟨b,carried mb hb,c,carried mc hc,ne⟩

private theorem ext_axes (x y : Window d) (h : ∀ i, axis x i = axis y i) : x = y := by
  induction d with
  | zero => rfl
  | succ n ih => exact Prod.ext (h 0) (ih x.2 y.2 (fun j => h j.succ))

private theorem fixed {a : Window d} {s : Fin d} (S : Island L U a s)
    (hx : U x ≠ 0) (hy : U y ≠ 0) (p : serves L i x) (j) (q : component L i j = 0) :
    axis y j = axis x j := by
  have eq := (fixed_outside S.direction (S.connected x hx)).2 i p
  obtain ⟨is,si⟩ := same_component eq
  have comp {x y z : Fin d} (a : Path L x y) (b : Path L y z) : Path L x z := by
    induction b with
    | nil => exact a
    | step _ e ih => exact .step ih e
  have f : component L s j = 0 := by
    by_cases u : Path L s j ∧ Path L j s
    · simp [component,comp is u.1,comp u.2 si] at q
    simp [component,u]
  exact (S.fixed y hy j f).trans (S.fixed x hx j f).symm

theorem rigid (h : Double L) (w : Five L) (r : Runs L K M)
    {a : Window d} {s : Fin d} (S : Island L U a s) (sub : ∀ z, K z ≤ U z)
    (mass : ∀ v, K v = 1 → count L v = 0 ∨ count L v = 2)
    (p : rich M i x ≠ 0) :
    TightLine L i x ∧ (carriers L i x).length = 3 ∧
    ∀ j y, M j y ≠ 0 → carriers L i x = carriers L j y → i = j ∧ x = y := by
  have m : M i x ≠ 0 := by unfold rich at p; split at p <;> first | exact p | contradiction
  have z := (r.grid h).marked i x m
  have v := r.own h x z i
  have t := r.triangle h mass (i:=i) (x:=x) (by rw [v]; exact m)
  refine ⟨t,t.three,?_⟩
  intro j y n eq
  have ij := same_axis t eq
  subst j
  refine ⟨rfl,Eq.symm (ext_axes y x ?_)⟩
  intro j
  by_cases ne : i=j
  · subst j; exact same_hole t z ((r.grid h).marked i y n) eq
  by_cases miss : seen M i j x = 0
  · have inside (c) (k : M i c ≠ 0) : U c ≠ 0 := by
      have a := (r.stays i c k).2 (axis c i)
      rw [put_back] at a
      have := sub c; omega
    exact fixed S (inside x m) (inside y n) (r.stays i x m).1 j (rich_all w r p j miss)
  obtain ⟨b,mb,c,mc,bc⟩ := contact h r mass m ne miss
  exact same_transverse mb mc eq ne bc

/-- Six markers (each with weight one), all with triples that cannot be
reused even by another marked line of smaller breadth. -/
theorem six_rigid (h : Double L) (w : Five L) (small : L.length < 2^d) :
    ∃ K M, Runs L K M ∧ Deficient L K ∧ Irreducible L K ∧
      6 ≤ sumI (fun i => census 1 1 (rich M i)) ∧
      ∀ i x, rich M i x ≠ 0 → rich M i x = 1 ∧ M i x = 1 ∧
        TightLine L i x ∧ (carriers L i x).length = 3 ∧
        ∀ j y, M j y ≠ 0 → carriers L i x = carriers L j y → i = j ∧ x = y := by
  obtain ⟨U,a,s,S,_,_,bad,_⟩ := focus_five h w small
  obtain ⟨K,M,sub,r,f,g⟩ := prune h S.binary S.closed bad
  have mass := tight h r f g (fun x => Nat.le_trans (degree_bound h r w x) (by decide))
  refine ⟨K,M,r,f,g,?_,?_⟩
  · have both : subtotal K (emptyAt L) + subtotal K (occupied L) = census 1 1 K := by
      unfold subtotal; rw [←census_add]; apply congrArg (census 1 1)
      funext x; unfold emptyAt occupied; split <;> omega
    have count2 : subtotal K (count L) = 2 * subtotal K (occupied L) := by
      unfold subtotal; rw [←census_mul]; apply congrArg (census 1 1)
      funext x
      by_cases k : K x = 0
      · simp [k]
      rcases mass x (by have := r.binary x; omega) with e|e <;> simp [occupied,e] <;> omega
    have := many_rich h w r
    unfold Deficient at f
    omega
  intro i x p
  have t := rigid h w r S sub mass p
  have q := sumI_ge (fun j => M j x) i
  rw [r.mark] at q
  have b := r.binary x
  unfold rich at p ⊢
  split at p
  · rename_i pos
    rw [ite_eq_left pos]
    have m : M i x = 1 := by unfold emptyAt at q; split at q <;> omega
    exact ⟨m,m,t⟩
  contradiction

end Ternary.Active.Refine.Foot
