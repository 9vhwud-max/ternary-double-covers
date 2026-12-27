import Ternary.HawfinchTickets

/-! A common set of rich axes with two-target or expensive reciprocal exits. -/
namespace Ternary.Hawfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

def Four (R : Fin d → Prop) :=
  ∃ a b c z, R a ∧ R b ∧ R c ∧ R z ∧ a≠b ∧ a≠c ∧ b≠c ∧ z≠a ∧ z≠b ∧ z≠c

def Traffic (A : List (Box d)) (i j k : Fin d) :=
  j≠k ∧ i≠k ∧ Joint A i j ∧
    (Joint A i k ∨ (Together A i j k ∧ ∀ v, 3≤tickets A i j v))

structure Network (A : List (Box d)) (R : Fin d → Prop) : Prop where
  four : Four R
  rich : ∀ i, R i → Rich A i
  local_test : ∀ i, R i → ∃ j k, R j ∧ R k ∧ Traffic A i j k

theorem group_size (h : ¬Small A) : Four (Solo A) := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro a b c z ha hb hc hz u v w
  by_cases ea : z=a
  · exact .inl ea
  by_cases eb : z=b
  · exact .inr (.inl eb)
  exact .inr (.inr (Classical.byContradiction (fun ec =>
    hn ⟨a,b,c,z,ha,hb,hc,hz,u,v,w,ea,eb,ec⟩)))

theorem neighbours (h : Knot L) (hi : Solo L i) :
    ∃ j k, Solo L j ∧ Solo L k ∧ Traffic L i j k := by
  rcases h.demands i hi with ⟨j,k,ne,a,b⟩|⟨j,a,⟨k,b⟩,cost,_⟩
  · exact ⟨j,k,joint_solo a,joint_solo b,ne,joint_ne b,a,.inl b⟩
  have he := joint_old (child_free L i) b
  exact ⟨old i j,old i k,joint_solo a,joint_solo he,joint_ne he,(old_ne i k).symm,a,
    .inr ⟨together_free b,fun v => by rw [ticket_free]; exact cost v⟩⟩

theorem rise {n : Nat} {B : List (Box n)} {f : Fin n → Fin d}
    {r : Box d → Box n} (p : Frame A B f r) {a b c : Fin n} (h : Traffic B a b c) :
    Traffic A (f a) (f b) (f c) := by
  refine ⟨fun h' => h.1 (p.inj h'),fun h' => h.2.1 (p.inj h'),
    joint_frame p h.2.2.1,?_⟩
  rcases h.2.2.2 with q|⟨q,t⟩
  · exact .inl (joint_frame p q)
  exact .inr ⟨together_frame p q,fun v => Nat.le_trans (t v) (ticket_frame p a b v)⟩

theorem read_network (h : Obstruction A (Rich A)) : ∃ R, Network A R := by
  obtain ⟨n,V,f,r,p,hk,hr⟩ := h
  let R (i) := ∃ a, Solo V a ∧ f a=i
  have mem (a) (ha : Solo V a) : R (f a) := ⟨a,ha,rfl⟩
  refine ⟨R,?_,?_,?_⟩
  · obtain ⟨a,b,c,z,ha,hb,hc,hz,u,v,w,x,y,t⟩ := group_size hk.many
    exact ⟨f a,f b,f c,f z,mem a ha,mem b hb,mem c hc,mem z hz,
      fun e => u (p.inj e),fun e => v (p.inj e),fun e => w (p.inj e),
      fun e => x (p.inj e),fun e => y (p.inj e),fun e => t (p.inj e)⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact hr a ha
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨b,c,hb,hc,hg⟩ := neighbours hk ha
  exact ⟨f b,f c,mem b hb,mem c hc,rise p hg⟩

end Ternary.Hawfinch
