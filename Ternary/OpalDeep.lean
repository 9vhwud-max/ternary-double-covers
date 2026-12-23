import Ternary.OpalQuietStrip
import Ternary.Nova

/-! A quiet coordinate at size sixteen cannot split off a second side
class even at the bit demand of a unit gap. -/
namespace Ternary.OpalDeep
open Lower Chart DawnMix CometCore KiteCore HaloAxis SupportCode
open Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2600000
variable {d : Nat}

private theorem present {A : List (Box d)} {t : Point d} (h : tally A t ≠ 0) :
    ∃ b ∈ A, hit b t=1 := by
  induction A with
  | nil => contradiction
  | cons b L ih =>
    rcases hitBit b t with e|e
    · have z : tally L t ≠ 0 := by simpa [tally,e] using h
      obtain ⟨c,m,x⟩ := ih z
      exact ⟨c,List.mem_cons_of_mem _ m,x⟩
    exact ⟨b,List.mem_cons_self,e⟩

theorem subadd {A B C : List (Box d)} (p : A.Perm (B++C))
    (u : Twice B) (v : Twice C) :
    CometCore.weight A ≤ CometCore.weight B + CometCore.weight C := by
  have e : tally A = fun t => tally B t + tally C t := by
    funext t
    rw [tallyPerm p]
    simp [tally]
  unfold CometCore.weight
  rw [←census_add]
  apply census_mono;intro x
  have := even u x
  have := even v x
  have h := congrArg (mass x) e
  rw [mass_add,mass_tally,mass_tally,mass_tally] at h
  unfold bit;omega

private theorem rate (x y : Nat) (a : 2 ≤ x) (b : 2 ≤ y) (e : x+y=16) :
    MintDual.basic x + MintDual.basic y ≤ 270 := by
  have t := (show ∀ n : Fin 15, 2 ≤ n.val →
      MintDual.basic n.val+MintDual.basic (16-n.val) ≤ 270 by decide +kernel)
      ⟨x,by omega⟩ a
  rw [show y=16-x by omega]
  exact t

theorem unitUnsplit {A B C : List (Box d)} (s : A.length=16)
    (g : 17*2^d ≤ CometCore.weight A) (p : A.Perm (B++C))
    (u : Twice B) (v : Twice C) (a : 0<B.length) (b : 0<C.length) : False := by
  have e : B.length+C.length=16 := by rw [p.length_eq,List.length_append] at s;exact s
  have hp : ∀ t, tally B t%2=0 := fun t => by have := u t;omega
  have hq : ∀ t, tally C t%2=0 := fun t => by have := v t;omega
  have := Mint.noUnit hp;have := Mint.noUnit hq
  have t := Nova.rate d hp (by omega)
  have r := Nova.rate d hq (by omega)
  have k := Nat.mul_le_mul_left (2^d) (rate _ _ (by omega) (by omega) e)
  rw [Nat.mul_add] at k
  have := subadd p u v
  have := NovaCover.dominates B;have := NovaCover.dominates C
  have := Nat.two_pow_pos d
  omega

theorem unitUniform {A : List (Box (d+1))} (p : Twice A) (s : A.length=16)
    (g : 17*2^(d+1) ≤ CometCore.weight A) (i : Fin (d+1)) (q : ¬Changes A i) :
    ∃ r, ∀ b ∈ A, axis b i=r := by
  obtain ⟨b,hb⟩ := List.exists_mem_of_length_pos (show 0 < A.length by omega)
  refine ⟨axis b i,?_⟩
  intro c hc
  apply Classical.byContradiction;intro ne
  let f := fun x : Box (d+1) => decide (axis x i=axis b i)
  let B := A.filter f
  let C := A.filter fun x => !f x
  have u : A.Perm (B++C) := (List.filter_append_perm f A).symm
  have e (t) : tally A t=tally B t+tally C t := by rw [tallyPerm u];simp [tally]
  have z (t) : tally B t=0 ∨ tally C t=0 := by
    by_cases j : tally B t=0
    · exact .inl j
    right
    apply Classical.byContradiction;intro l
    obtain ⟨x,m,r⟩ := present j
    obtain ⟨y,n,w⟩ := present l
    obtain ⟨mx,ex⟩ := List.mem_filter.mp m
    obtain ⟨my,ey⟩ := List.mem_filter.mp n
    refine q ⟨t,x,mx,y,my,r,w,?_⟩
    simp only [f,decide_eq_true_eq] at ex
    intro h
    simp [f,←h,ex] at ey
  have bp : Twice B := fun t => by have := p t;have := e t;have := z t;omega
  have cp : Twice C := fun t => by have := p t;have := e t;have := z t;omega
  have x : b ∈ B := List.mem_filter.mpr ⟨hb,by simp [f]⟩
  have y : c ∈ C := List.mem_filter.mpr ⟨hc,by simp [f,ne]⟩
  exact unitUnsplit s g u bp cp (List.length_pos_of_mem x) (List.length_pos_of_mem y)

theorem unsplit {A B C : List (Box d)} (s : A.length=16)
    (g : 18*2^d ≤ CometCore.weight A) (p : A.Perm (B++C))
    (u : Twice B) (v : Twice C) (a : 0<B.length) (b : 0<C.length) : False :=
  unitUnsplit s (by omega) p u v a b

theorem uniform {A : List (Box (d+1))} (p : Twice A) (s : A.length=16)
    (g : 18*2^(d+1) ≤ CometCore.weight A) (i : Fin (d+1)) (q : ¬Changes A i) :
    ∃ r, ∀ b ∈ A, axis b i=r :=
  unitUniform p s (by omega) i q

theorem shape {A : List (Box (d+1))} (p : Twice A) (s : A.length=16)
    (g : 18*2^(d+1) ≤ CometCore.weight A) (i : Fin (d+1)) (q : ¬Changes A i) :
    (∀ b ∈ A, ∃ v, axis b i=.omitOne v) ∨ ∃ v, ∀ b ∈ A, axis b i=.one v := by
  obtain ⟨r,h⟩ := uniform p s g i q
  cases r with
  | one v => exact .inr ⟨v,h⟩
  | omitOne v => exact .inl fun b m => ⟨v,h b m⟩

private theorem lift (i : Fin (d+1)) (j : Fin d) :
    ∃ k : Fin (d+1), ∀ b : Box (d+1), axis (shrink b i) j = axis b k := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ⟨j.succ,fun _ => rfl⟩
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ⟨0,fun _ => rfl⟩
      | succ j =>
        obtain ⟨k,t⟩ := ih i j
        exact ⟨k.succ,fun b => t b.2⟩

private theorem child {A : List (Box (d+1))} (a : OpalQuiet.Shape A) (i : Fin (d+1)) :
    OpalQuiet.Shape (Iris.erase A i) := by
  intro j
  obtain ⟨k,t⟩ := lift i j
  rcases a k with p|⟨v,p⟩
  · left;intro b m
    obtain ⟨c,h,rfl⟩ := List.mem_map.mp m
    rw [t];exact p c h
  right;refine ⟨v,?_⟩;intro b m
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp m
  rw [t];exact p c h

theorem upper {A : List (Box d)} (p : Twice A) (s : A.length=16) (a : OpalQuiet.Shape A) :
    48*CometCore.weight A ≤ 880*2^d := by
  induction d with
  | zero =>
    have z := LimeChecker.bound (A:=A) (fun t => by have := p t;omega) (fun i => Fin.elim0 i)
    omega
  | succ d ih =>
    by_cases u : ∀ i, ∀ b ∈ A, ∃ v, axis b i=.omitOne v
    · have e := NovaPoint.estimate (A:=A) (fun t => by have := p t;omega) u
      have r := NovaPoint.joint p u
      rw [s] at r e
      have := Nat.two_pow_pos (d+1)
      omega
    obtain ⟨i,v,t⟩ : ∃ i v, ∀ b ∈ A, axis b i=.one v := by
      apply Classical.byContradiction;intro no
      exact u fun i => (a i).resolve_right (fun z => no ⟨i,z⟩)
    obtain ⟨q,z⟩ := OpalQuiet.strip p i v t
    have r := ih q (by simp [Iris.erase,s]) (child a i)
    rw [z,Nat.pow_succ];omega

theorem thin {A : List (Box d)} (p : Twice A) (s : A.length=16) (a : OpalQuiet.Shape A) :
    CometCore.weight A < 19*2^d := by
  have := upper p s a
  have := Nat.two_pow_pos d
  omega

end Ternary.OpalDeep
