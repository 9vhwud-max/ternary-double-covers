import Ternary.BrantReceipt

namespace Ternary.Brant
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover
open Heron Pine
open Auk

/-! Two changes of letters suffice to reach a forced witness. -/

section
variable {i k : Fin d} {v w : Window d}

/-- Move from one letter to a different letter, not a star. -/
def Hop (i : Fin d) (x y : Window d) : Prop :=
  ∃ a b : Ink, axis x i=some a ∧ a≠b ∧ child x i b=y

def Route (i k : Fin d) (x y : Window d) : Prop :=
  ∃ u, Hop i x u ∧ Hop k u y

theorem Hop.symm (h : Hop i v w) : Hop i w v := by
  obtain ⟨a,b,e,ne,rfl⟩ := h
  refine ⟨b,a,child_axis _ _ _,Ne.symm ne,?_⟩
  rw [child,child,put_twice,←e,put_back]

theorem Hop.outside (h : Hop i v w) (r : Fin d) (ne : i≠r) : axis w r=axis v r := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  rw [child,axis_put_other _ _ _ _ ne]

theorem Route.symm (h : Route i k v w) : Route k i w v := by
  obtain ⟨u,p,q⟩ := h
  exact ⟨u,q.symm,p.symm⟩

theorem Route.outside (h : Route i k v w) (r : Fin d) (ir : i≠r) (kr : k≠r) :
    axis w r=axis v r := by
  obtain ⟨_,p,q⟩ := h
  exact (q.outside r kr).trans (p.outside r ir)

def trio (i : Fin d) (f : Weight d) (v : Window d) := sum3 (fun a => f (child v i a))

def alt (i : Fin d) (f : Weight d) (v : Window d) :=
  if axis v i=none then 0 else trio i f v - f v

def reach (i k : Fin d) (f : Weight d) := alt i (alt k f)

theorem Hop.pays (h : Hop i v w) (f : Weight d) : f w ≤ alt i f v := by
  obtain ⟨a,b,e,ne,rfl⟩ := h
  obtain ⟨t,ta,tb⟩ := last_ink ne
  have eq : child v i a=v := by rw [child,←e,put_back]
  rw [alt,ite_eq_right (show axis v i≠none by simp [e]),trio,
    shuffled _ (Ne.symm ne) ta (Ne.symm tb),eq]
  omega

theorem Route.pays (h : Route i k v w) (f : Weight d) : f w ≤ reach i k f v := by
  obtain ⟨_,p,q⟩ := h
  exact Nat.le_trans (q.pays f) (p.pays (alt k f))
end

/-! A two-letter move has cost two rather than four. -/

section
theorem letter_transport (i : Fin d) (f : Weight d) :
    tally (tailCost i (trio i f))=3*tally (tailCost i f) := by
  have ht (v : Window d) :
      (if axis v i=none then sum3 (fun x => trio i f (child v i x)) else 0) =
      3*(if axis v i=none then sum3 (fun x => f (child v i x)) else 0) := by
    split
    · simp only [sum3,trio,child,put_twice]; omega
    simp
  have hp := transport 1 1 i (trio i f)
  have hq := transport 1 1 i f
  rw [funext ht,census_mul] at hp
  simp only [Nat.one_mul] at hp hq
  rw [hq] at hp
  exact hp.symm

theorem alt_cost (i : Fin d) (f : Weight d) : tally (alt i f) ≤ 2*tally f := by
  have he (v : Window d) : alt i f v + tailCost i f v=tailCost i (trio i f) v := by
    cases h : axis v i with
    | none => simp [alt,tailCost,h]
    | some a =>
      have hp : child v i a=v := by rw [child,←h,put_back]
      have hu : f v ≤ trio i f v := by
        have ht := one3 (fun t => f (child v i t)) a
        rw [hp] at ht
        exact ht
      simp only [alt,tailCost,h,Option.some_ne_none,ite_false]
      omega
  have ha := congrArg (@tally d) (funext he)
  have hb : tally (tailCost i f) ≤ tally f := by
    apply census_mono
    intro v; unfold tailCost; split <;> omega
  rw [show tally (fun v => alt i f v + tailCost i f v) =
      tally (alt i f)+tally (tailCost i f) from census_add 1 1 _ _,letter_transport] at ha
  omega

theorem reach_cost (i k : Fin d) (f : Weight d) :
    tally (reach i k f) ≤ 4*tally f := by
  have := alt_cost i (alt k f)
  have := alt_cost k f
  unfold reach; omega

theorem resample {v : Window d} (hv : shares I c v) (f : Weight d) : f v ≤ sweep I f c := by
  induction I generalizing v f with
  | nil => simp [sweep,hv.fixed]
  | cons i l ih =>
    have he : shares l c (put v i (axis c i)) := by
      intro j hj
      by_cases e : i=j
      · subst j; exact axis_put_self _ _ _
      rw [axis_put_other _ _ _ _ e]
      exact hv j (by simp [hj,Ne.symm e])
    have hh := ih he (inflate i f)
    have hp : inflate i f (put v i (axis c i))=inflate i f v := by
      simp only [inflate,sum3,child,put_twice]
    rw [hp] at hh
    refine Nat.le_trans ?_ hh
    unfold inflate
    cases h : axis v i with
    | none => rw [←h,put_back]; omega
    | some z =>
      have ht := one3 (fun t => f (child v i t)) z
      have hw : child v i z=v := by rw [child,←h,put_back]
      rw [hw] at ht
      exact Nat.le_trans ht (Nat.le_add_left _ _)
end

/-! The exact location of the forced witness and its source. -/

section
variable {i j k : Fin d}

/-- Three ordered, distinct requests with matching two-axis colours. -/
structure Match (L : List (Box d)) (v : Window d) (i j k : Fin d) : Prop where
  ij : i≠j
  ik : i≠k
  jk : j≠k
  hi : tick L v i=1
  hj : tick L v j=1
  hk : tick L v k=1
  same : colour L v i k=colour L v j k

/-- Only record a witness when its two nearby requests can also be recovered. -/
structure Cert (L : List (Box d)) (v : Window d) (i j k : Fin d) : Prop where
  ij : i≠j
  ik : i≠k
  jk : j≠k
  spoke : Spoke L v i j k
  source : ∃ x, Route i k v x ∧ tick L x j=1 ∧ tick L x k=1

theorem near_pin (h : Double L) (u : Match L c i j k) (hf : Firm L [i,j,k] c) :
    (∃ v, Route k i c v ∧ Cert L v i j k) ∨
    (∃ v, Route k j c v ∧ Cert L v j i k) := by
  obtain ⟨ij,ik,jk,hi,hj,hk,e⟩ := u
  have li := tick_live hi
  have lj := tick_live hj
  have lk := tick_live hk
  obtain ⟨x,hx⟩ := letter li
  obtain ⟨y,hy⟩ := letter lj
  obtain ⟨z,hz⟩ := letter lk
  have hp := bundle h ij ik jk hf
  obtain ⟨fi,fj,fk⟩ := full_base h ij ik jk hp hx hy hz li lj lk
  obtain ⟨t,a,b,ha,hb⟩ := gaps h ij ik jk hp hx hy hz fi fj fk e
  have ht : z≠t := by intro r; subst t; have := fi a; omega
  have hu : Hop k c (child c k t) := ⟨z,t,hz,ht,rfl⟩
  have base : child c k t=tile c i j k x y t := by
    exact (congrArg (fun v => child v k t) (home hx hy hz).symm).trans (tile_k ik jk t)
  obtain ⟨ra,rb,pa|pb⟩ := hp.pin fi fj fk ha hb
  · have ne : x≠a := by intro r; subst a; have := fk t; omega
    have p : Route k i c (tile c i j k a y t) :=
      ⟨_,hu,x,a,(hu.outside _ (Ne.symm ik)).trans hx,ne,by rw [base,tile_i]⟩
    exact .inl ⟨_,p,ij,ik,jk,left_spoke h ij ik jk (fk t) ra pa,c,p.symm,hj,hk⟩
  · have ne : y≠b := by intro r; subst b; have := fk t; omega
    have p : Route k j c (tile c i j k x b t) :=
      ⟨_,hu,y,b,(hu.outside _ (Ne.symm jk)).trans hy,ne,by rw [base,tile_j ij]⟩
    exact .inr ⟨_,p,Ne.symm ij,jk,ik,right_spoke h ij ik jk (fk t) rb pb,c,p.symm,hi,hk⟩
end

end Ternary.Brant
