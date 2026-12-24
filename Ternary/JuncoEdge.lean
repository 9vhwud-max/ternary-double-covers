import Ternary.FiberPair

/-! The interaction graph of omission columns of a partial double cover. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

abbrev Z := Fin 3
variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}

def Alive (L : Fam) (i : Nat) := ∀ v : Z, ∃ w ∈ L, w i = v

def Cross (L : Fam) (i j : Nat) (a b : Z) :=
  ∀ w ∈ L, w i = a ∨ w j = b

def Edge (L : Fam) (i j : Nat) :=
  ∀ a b : Z, ∃ w ∈ L, w i ≠ a ∧ w j ≠ b

def Star (I : Ax) (L : Fam) (i : Nat) :=
  ∀ j ∈ I, j ≠ i → Edge L i j

def Complete (I : Ax) (L : Fam) :=
  ∀ i ∈ I, Star I L i

def Closed (I : Ax) (L : Fam) :=
  ∀ ⦃i j k⦄, i ∈ I → j ∈ I → k ∈ I → i ≠ j → i ≠ k → j ≠ k →
    Edge L i j → Edge L i k → Edge L j k

@[simp] theorem mem_cut : x ∈ cut L i a ↔ x ∈ L ∧ x i ≠ a := by simp [cut]
@[simp] theorem mem_part : x ∈ part L i a ↔ x ∈ L ∧ x i = a := by simp [part]

theorem cut_comm (L : Fam) (i j : Nat) (a b : Z) :
    cut (cut L i a) j b = cut (cut L j b) i a := by
  simp only [cut,List.filter_filter,Bool.and_comm]

theorem erase_in (e : j ≠ i) (h : j ∈ I) : j ∈ I.erase i :=
  (List.mem_erase_of_ne e).mpr h

theorem erase_ne (d : I.Nodup) (h : j ∈ I.erase i) : j ≠ i := by
  intro e;subst j;exact d.not_mem_erase h

theorem twoOthers (a : Z) : ∃ b c : Z, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  revert a;decide

theorem third (a b : Z) : ∃ c : Z, c ≠ a ∧ c ≠ b := by revert a b;decide

theorem exhaust (d : a ≠ b) (e : a ≠ c) (f : b ≠ c) (v : Z) :
    v = a ∨ v = b ∨ v = c := by revert a b c v;decide

theorem Edge.symm (h : Edge L i j) : Edge L j i := by
  intro a b;obtain ⟨w,hw,hb,ha⟩ := h b a;exact ⟨w,hw,ha,hb⟩

theorem Cross.symm (h : Cross L i j a b) : Cross L j i b a :=
  fun w hw => (h w hw).symm

theorem Cross.notEdge (h : Cross L i j a b) : ¬Edge L i j := by
  intro e;obtain ⟨w,hw,ha,hb⟩ := e a b;exact (h w hw).elim ha hb

theorem crossed (h : ¬Edge L i j) : ∃ a b, Cross L i j a b := by
  unfold Edge at h
  obtain ⟨a,h⟩ := Classical.not_forall.mp h
  obtain ⟨b,h⟩ := Classical.not_forall.mp h
  refine ⟨a,b,fun x hx => ?_⟩
  by_cases z : x i = a
  · exact .inl z
  exact .inr (Classical.byContradiction fun y => h ⟨x,hx,z,y⟩)

theorem Edge.lift (h : Edge (cut L i a) j k) : Edge L j k := by
  intro u v;obtain ⟨w,hw,e⟩ := h u v;exact ⟨w,(mem_cut.mp hw).1,e⟩

theorem Edge.center (h : Edge L i j) (p : Cross L i k a b) (q : Cross L j k c v) :
    b = v := by
  obtain ⟨w,hw,u,z⟩ := h a c
  exact ((p w hw).resolve_left u).symm.trans ((q w hw).resolve_left z)

theorem Cross.only (h : Cross L i j a b) (hx : x ∈ L) (ne : x i ≠ a) :
    x j = b := (h x hx).resolve_left ne

theorem common (I : Ax) (x y : W) :
    ∃ w : W, hitOn I x w = 1 ∧ hitOn I y w = 1 := by
  have e (i) := third (x i) (y i)
  let w := fun i => Classical.choose (e i)
  refine ⟨w,?_⟩
  induction I with
  | nil => exact ⟨rfl,rfl⟩
  | cons i I ih =>
    have g : w i ≠ x i ∧ w i ≠ y i := Classical.choose_spec (e i)
    simp only [hitOn,ite_eq_right (Ne.symm g.1),ite_eq_right (Ne.symm g.2)];exact ih

theorem inside (hx : x ∈ L) (I : Ax) (w : W) : hitOn I x w ≤ freq I L w := by
  unfold freq
  induction L with
  | nil => contradiction
  | cons b L ih =>
    rw [total_cons]
    rcases List.mem_cons.mp hx with rfl|e
    · omega
    · have := ih e;omega

end Ternary.Junco
