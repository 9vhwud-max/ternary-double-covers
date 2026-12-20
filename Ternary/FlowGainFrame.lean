import Ternary.FlowGainScar
import Ternary.CarrierSupport

/-! Every shortfall forces a single pair of actual occurrences and
two different crossing completions through their common mark. -/
namespace Ternary.Active.Refine.Cascade.Flow
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A C : Fin d → Prop} {r : Fin d → Nat}
  {i j : Fin d} {x : Window d} {K : Window d → Nat}

open SupportCode Foot Foot.Offset
variable {M : Fin d → Window d → Nat}

private theorem no_two (f : Cut → Nat) (cap : ∀ u, 2*f u ≤ sum4 f ∧ f u % 2 = 0)
    (mod : sum4 f % 4 = 2) (a b : Cut) (ha : f a = 0) (hb : f b = 0) : a = b := by
  have := cap none; have := cap (some 0); have := cap (some 1); have := cap (some 2)
  have cuts (u : Cut) : u=none ∨ u=some 0 ∨ u=some 1 ∨ u=some 2 := by
    cases u with
    | none => simp
    | some q => simp; omega
  simp only [sum4,sum3] at *
  rcases cuts a with rfl|rfl|rfl|rfl <;> rcases cuts b with rfl|rfl|rfl|rfl <;> first | rfl | omega

private theorem split_live (h : Double L) (a : Live L A i x) (p : count L x = 2) :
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
  rw [a.1.2.1] at line
  have rem : allAt i (count R) x % 4 = 2 := by
    simp only [allAt,sum4,sum3,f,p] at line e ⊢; omega
  obtain ⟨v,z⟩ := a.2
  have old : count R (put x i (axis x i)) = 0 := by
    have q := f (axis x i); rw [put_back,p,hb] at q; rw [put_back]; omega
  have new : count R (put x i v) = 0 := by rw [f] at z; omega
  have eq := no_two (fun u => count R (put x i u)) cap rem _ _ old new
  rw [←eq,put_back,p] at z; contradiction


private theorem anchor {t : Box d} (i : Fin d) (m : t ∈ Carrier.atPoint L x) :
    t ∈ carriers L i x := by
  obtain ⟨u,e⟩ := Carrier.marked.mp m
  exact carried (u:=axis x i) u (by rw [put_back,e])

/-- The extra occurrence is not a member of the light pair. -/
private theorem outer_third (cov : Double L) (p : Live L A i x) (n : count L x = 2) :
    ∃ t ∈ carriers L i x, oddHit x t = 0 := by
  apply Classical.byContradiction; intro no
  have e : carriers L i x = Carrier.atPoint L x := by
    have same (M : List (Box d)) (sub : ∀ t ∈ M, t ∈ L) :
        carriers M i x = Carrier.atPoint M x := by
      induction M with
      | nil => rfl
      | cons t M ih =>
        have m := sub t (by simp)
        have row := ih (fun v k => sub v (List.mem_cons_of_mem _ k))
        have iff : meets i x t = true ↔ oddHit x t = 1 := by
          constructor
          · intro a
            have nz : oddHit x t ≠ 0 := fun z => no ⟨t,List.mem_filter.mpr ⟨m,a⟩,z⟩
            unfold oddHit at *; omega
          intro a
          exact (List.mem_filter.mp (anchor i (Carrier.marked.mpr ⟨m,a⟩))).2
        unfold carriers Carrier.atPoint at *
        simp only [List.filter_cons,iff,decide_eq_true_eq,row]
    exact same L (fun _ a => a)
  have h := Corner.line_mod cov x i
  rw [p.1.2.1,carrier_sum,e,Carrier.point_size,n] at h; contradiction


def Gap (x : Window d) (t : Box d) (i : Fin d) :=
  Foot.edge (axis t i) (axis x i) = 0 ∧
    ∀ j, i ≠ j → Foot.edge (axis t j) (axis x j) = 1

def Frame (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  h A x ≤ 3 ∧
  ∃ i j b c, ¬ A i ∧ A j ∧ changes L i j ∧
    count L (put x i none) = 0 ∧ Y L A (put x i none) = 1 ∧
    (∃ v, count L (put x j v) = 0) ∧ Carrier.atPoint L x = [b,c] ∧
    axis b i ≠ axis c i ∧ axis b j ≠ axis c j ∧
    isPair (axis b i) = 1 ∧ isPair (axis c i) = 1 ∧
    ∃ t ∈ L, ∃ u ∈ L, t ≠ u ∧ isPair (axis t i) = 1 ∧ Gap x t i ∧ Gap x u j

theorem support (cov : Double L) (five : size A = 5) (p : Pick L A M (occupied L))
    (due : scar L A C r M x ≠ 0) : Frame L A x := by
  obtain ⟨z,hx,_⟩ := exposed cov five p due
  obtain ⟨i,j,a,f,v,_,q,si,sy,e⟩ := outgoing cov five p due
  obtain ⟨b,c,t⟩ := Carrier.two z
  have diff : axis b j ≠ axis c j := by
    obtain ⟨r,m,s,k,y,g,w⟩ := split_live cov q z
    have u := Carrier.marked.mpr ⟨m,y⟩
    have h := Carrier.marked.mpr ⟨k,g⟩
    simp only [t,List.mem_cons] at u h
    grind
  obtain ⟨pb,pc,o,no,po,go,rt⟩ := Carrier.complete cov t v si
  obtain ⟨u,nu,gu⟩ := outer_third cov q z
  have hu := (List.mem_filter.mp nu)
  have uu := in_line hu.2 (axis x j)
  rw [put_back,gu] at uu
  have ne : o ≠ u := by
    intro eq
    have ij : i ≠ j := fun g => a (g.symm ▸ f)
    have atj := rt j ij
    rw [eq,←uu] at atj; contradiction
  exact ⟨hx,i,j,b,c,a,f,e,si,sy,q.2,t,Carrier.split cov t v,diff,pb,pc,
    o,no,u,hu.1,ne,po,⟨go,rt⟩,uu.symm,fun k ne => transverse nu ne⟩

theorem no_frame (cov : Double L) (five : size A = 5) (n : Two L A C)
    (o : Ordered L A C r) (tied : ∀ i j, ¬A i → ¬A j → rank L i = rank L j)
    (nf : ∀ x, ¬ Frame L A x) :
    182547 * 2^d ≤ 182272 * L.length ∧
    ∀ U, (∀ x, U x ≤ 1) → subtotal U (count L) ≤ subtotal U (fun _ => 1) →
      182272 * (subtotal U (fun _ => 1) - subtotal U (count L)) + 275 * 4^d ≤
        182272 * (subtotal (outside U) (count L) - subtotal (outside U) (fun _ => 1)) := by
  obtain ⟨M,p⟩ := pick_guard (universal cov tied)
  have z (x) : scar L A C r M x = 0 :=
    Classical.byContradiction fun b => nf x (support cov five p b)
  apply compensation cov five n p o
  rw [funext z,census_const,Nat.zero_mul]; exact Nat.zero_le _

noncomputable def frameCount (L : List (Box d)) (A : Fin d → Prop) :=
  census 1 1 (fun x => if Frame L A x then 1 else 0)

private theorem fee_cap (cov : Double L) (five : size A = 5) (p : Pick L A M (occupied L))
    (x : Window d) : scar L A C r M x ≤ 4550 * (if Frame L A x then 1 else 0) := by
  by_cases q : scar L A C r M x = 0
  · simp [q]
  rw [ite_eq_left (support cov five p q),Nat.mul_one]
  obtain ⟨mass,g,_⟩ := exposed cov five p q
  have a : active L A x = 1 := by
    obtain ⟨_,_,_,_,_,_,v,_⟩ := outgoing cov five p q
    exact here v
  have l := (local_price cov five p (show count L x ≠ 0 by omega)).2.1
  have t : penalty L A (occupied L) w x = 14 * w (h A x) := by
    simp [penalty,occupied,emptyAt,mass,a]
  have m : w (h A x) ≤ 325 := by
    rcases (show h A x = 0 ∨ h A x = 1 ∨ h A x = 2 ∨ h A x = 3 by omega)
      with u|u|u|u <;> rw [u] <;> decide
  unfold scar debit credit
  rw [t]
  omega

theorem frame_count (cov : Double L) (five : size A = 5) (n : Two L A C)
    (o : Ordered L A C r) (tied : ∀ i j, ¬A i → ¬A j → rank L i = rank L j)
    (sm : L.length ≤ 2^d) :
    825 * 4^d + 546816 * (2^d * (2^d-L.length)) ≤ 582400 * frameCount L A := by
  obtain ⟨M,p⟩ := pick_guard (universal cov tied)
  have t := joint cov five n p r
  have z : pool A (toll L A C r) = 0 := by simp [pool,subtotal,no_toll o,census_const]
  have bound := census_mono 1 1 (fee_cap (C:=C) (r:=r) cov five p)
  rw [census_mul] at bound
  have b := Nat.mul_le_mul_left (2^d) sm
  rw [Nat.mul_sub]
  unfold frameCount
  rw [show 4^d = 2^d * 2^d by rw [←Nat.mul_pow]] at *
  omega

end Ternary.Active.Refine.Cascade.Flow
