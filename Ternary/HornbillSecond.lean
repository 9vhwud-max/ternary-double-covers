import Ternary.HornbillPages

namespace Ternary.Hornbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo
open Gallinule

/-! Only planes of area at least twelve may have to pay twice. -/

section
def narrow (L : List (Box d)) (v : Window d) (i j k : Fin d) : Prop :=
  Pivot L v i j k ∧ loadAt L v j=2

theorem double_fee (h : Cell L J v) (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (g : loadAt L v k=3)
    {t a : Ink}
    (ei : loadAt L (child v k t) i=2) (ej : loadAt L (child v k t) j=2)
    (fi : ∀ z, z≠t → loadAt L (child v k z) i=3)
    (fj : ∀ z, z≠t → loadAt L (child v k z) j=3)
    (at' : a≠t) (heavy : 8<sizeAt L (child v k a) i j) :
    2≤lineSum k (fun w => bothFees L w i j k) v := by
  obtain ⟨s,sa,st⟩ := last_ink at'
  let f (u : Ink) := bothFees L (child v k u) i j k
  have p := paid ij (show loadAt L (child v k a) k=3 by rw [steady,g])
    ⟨fi _ at',fj _ at',heavy⟩
  have e : f a+f s≤lineSum k (fun w => bothFees L w i j k) v := sum3_two f (Ne.symm sa)
  apply Nat.le_trans _ e
  by_cases q : 8<sizeAt L (child v k s) i j
  · have r := paid ij (show loadAt L (child v k s) k=3 by rw [steady,g])
      ⟨fi _ st,fj _ st,q⟩
    exact Nat.add_le_add p.1 r.1
  obtain ⟨w,b⟩ := across h hi hj hk ij ik jk g ei ej fi fj at' st (Ne.symm sa)
    (Nat.le_of_not_lt q)
  have he : f a=2 := p.2 (by omega)
  omega

theorem alternative (h : Cell L J v) (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (m : Matched L v i j k) :
    (∃ t, ¬Matched L (child v k t) i j k) ∧
    (2≤lineSum k (fun w => bothFees L w i j k) v ∨
      ∃ t, narrow L (child v k t) i j k ∨ narrow L (child v k t) j i k) := by
  obtain ⟨z,hz⟩ := h.letter k hk
  obtain ⟨⟨di,dk,ei⟩,⟨dj,_,ej⟩,e⟩ := m
  obtain ⟨t,p,q⟩ := coloured hz (cross_gap h hi hk ik di dk ei)
    (cross_gap h hj hk jk dj dk ej) e
  obtain ⟨ti,fi⟩ := vacancy_lines h hi hk ik di dk ei p
  obtain ⟨tj,fj⟩ := vacancy_lines h hj hk jk dj dk ej q
  refine ⟨⟨t,?_⟩,?_⟩
  · intro f; have := f.1.1; omega
  by_cases a : ∃ u, u≠t ∧ 8<sizeAt L (child v k u) i j
  · obtain ⟨u,hu,eu⟩ := a
    exact .inl (double_fee h hi hj hk ij ik jk dk ti tj fi fj hu eu)
  have b (u : Ink) (hu : u≠t) : sizeAt L (child v k u) i j≤8 :=
    Nat.le_of_not_lt (fun eu => a ⟨u,hu,eu⟩)
  right
  refine ⟨t,?_⟩
  rcases pin_choice h hi hj hk ij ik jk ⟨⟨di,dk,ei⟩,⟨dj,dk,ej⟩,e⟩ p q b with pv|pv
  · exact Or.inl ⟨pv,tj⟩
  exact Or.inr ⟨pv,ti⟩

theorem first_count (h : Cell L J v) (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    lineSum k (fun w => unitCost (Matched L w i j k)) v ≤
      lineSum k (fun w => bothFees L w i j k) v+
      2*(lineSum k (fun w => unitCost (narrow L w i j k)) v+
      lineSum k (fun w => unitCost (narrow L w j i k)) v) := by
  simp only [lineSum]
  by_cases hv : 0<sum3 (fun z => unitCost (Matched L (child v k z) i j k))
  · obtain ⟨z,hz⟩ := some_term hv
    have a := alternative (h.move hk z) hi hj hk ij ik jk hz
    simp only [lineSum,child_same] at a
    obtain ⟨⟨t,ht⟩,b⟩ := a
    have c := upper3 (fun u => unitCost (Matched L (child v k u) i j k))
      (fun _ => on_bound _) t
    rw [on_false ht] at c
    rcases b with g|⟨u,pu|pu⟩
    · simp only [sum3] at c g ⊢; omega
    · have d := one3 (fun w => unitCost (narrow L (child v k w) i j k)) u
      rw [on_true pu] at d; simp only [sum3] at c d ⊢; omega
    have d := one3 (fun w => unitCost (narrow L (child v k w) j i k)) u
    rw [on_true pu] at d; simp only [sum3] at c d ⊢; omega
  omega
end

/-! A partial pivot rules out a second opening at its vacant target. -/

section
noncomputable def net (L : List (Box d)) (v : Window d) (i j k : Fin d) :=
  (rim L v i-door L v j i)*door L v j k

theorem net_exact (h : Cell L J v) (hi : i∈J) (hj : j∈J) (k : Fin d) :
    net L v i j k+prongs L v i k j=rim L v i*door L v j k := by
  rw [net,prongs,←Nat.add_mul,Nat.sub_add_cancel (door_cost h hi hj).1]

theorem net_paid (e : narrow L (child v i x) i j k) :
    1≤lineSum i (fun w => net L w i j k) v := by
  obtain ⟨⟨p,⟨t,q⟩,_⟩,ht⟩ := e
  rw [child_same] at q
  obtain ⟨a,b,u⟩ := q
  have xt : x≠t := by intro h; subst x; omega
  have z : ¬Opens L (child v i t) j i := by
    intro r
    have w := open_at r x (by simpa only [child_axis,ne_eq,Option.some.injEq] using xt)
    rw [child_same] at w
    omega
  have e1 : net L (child v i t) i j k=1 := by simp [net,rim,door,a,b,u,z]
  rw [←e1]
  exact one3 (fun s => net L (child v i s) i j k) t

theorem second_count (ik : i≠k) (ij : i≠j) (jk : j≠k) :
    lineSum i (fun w => unitCost (narrow L w i j k)) v ≤
      lineSum i (fun w => net L w i j k) v := by
  let f (s : Ink) := unitCost (narrow L (child v i s) i j k)
  change sum3 f≤_
  by_cases hv : 0<sum3 f
  · obtain ⟨z,hz⟩ := some_term (p:=fun s => narrow L (child v i s) i j k) hv
    have zero (a : Ink) (ha : a≠z) : f a=0 :=
      on_false (fun u => ha (pivot_single ik ij jk u.1 hz.1))
    obtain ⟨a,b,ha,hb,hab⟩ := other_two z
    rw [shuffled _ ha hb hab,zero a ha,zero b hb,show f z=1 from on_true hz]
    exact net_paid hz
  omega

noncomputable def revised (L : List (Box d)) (v : Window d) (k i j : Fin d) :=
  bothFees L v i j k+2*(net L v i j k+net L v j i k)+diagonal L v k i j

variable (P : Field L J)

theorem metered (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    P.sum (fun v => unitCost (Matched L v i j k)) ≤
    P.sum (fun v => bothFees L v i j k+2*(net L v i j k+net L v j i k)) := by
  have a : P.sum (fun v => unitCost (Matched L v i j k)) ≤
      P.sum (fun v => bothFees L v i j k+
        2*(unitCost (narrow L v i j k)+unitCost (narrow L v j i k))) := by
    apply P.transfer hk
    intro v h
    rw [line_add,line_scale,line_add]
    exact first_count h hi hj hk ij ik jk
  have b : P.sum (fun v => unitCost (narrow L v i j k)) ≤
      P.sum (fun v => net L v i j k) := P.transfer hi (fun _ _ => second_count ik ij jk)
  have c : P.sum (fun v => unitCost (narrow L v j i k)) ≤
      P.sum (fun v => net L v j i k) := P.transfer hj (fun _ _ => second_count jk ij.symm ik)
  rw [P.add,P.mul,P.add] at a ⊢
  omega

theorem angle_charge (hk : k∈J) (hi : i∈J) (hj : j∈J) :
    P.sum (fun v => angle L v k i j) ≤ P.sum (fun v => revised L v k i j) := by
  by_cases ij : i=j
  · subst j
    exact P.le (fun v _ => Nat.le_trans (angle_diag L v i k) (Nat.le_add_left _ _))
  by_cases ik : i=k
  · subst i; apply P.le; intro v _; simp [angle,arc]
  by_cases jk : j=k
  · subst j; apply P.le; intro v _; simp [angle,arc]
  have e (w : Window d) : angle L w k i j=unitCost (Matched L w i j k) := by
    simp only [angle,arc,ik,jk,ite_false,Matched,unitCost]
    (repeat split) <;> first | decide | grind
  simp only [e,revised,diagonal,ite_eq_right (Ne.symm ij),Nat.add_zero]
  exact metered P hi hj hk ij ik jk
end

end Ternary.Hornbill
