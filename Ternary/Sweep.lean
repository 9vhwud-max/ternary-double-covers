import Ternary.CoarseSound

/-! Kernel-checked finite elimination of residual support counts.
The two optimal slices have already been normalized by symmetry. -/
namespace Ternary.Support

private def upto (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n+1 => f (n+1) && upto f n

private def cap (x y z : Nat) : Nat :=
  min ((x+y+z)/2) (min (x+y) (min (x+z) (y+z)))

private def place (n c rest : Nat) (next : Nat → Nat → Bool) :=
  decide (c+rest < n) ||
  upto (fun v => decide (v+rest < n) || next v (n-v)) (min c n)

/-- In the coordinate split (a,b), b may be nonzero only on masks
1,2,5,6,7. Its total is the size of the third slice plus one. -/
private def sweep (y z : P3) : Bool :=
  let u := cap 3 y.1.1.2 z.1.1.2
  let v := cap 0 y.1.2.1 z.1.2.1
  let w := cap 0 y.2.1.2 z.2.1.2
  let t := cap 4 y.2.2.1 z.2.2.1
  let r := cap 4 4 z.2.2.2
  place (size3 z+1) u (v+w+t+r) fun i n =>
  place n v (w+t+r) fun j n =>
  place n w (t+r) fun k n =>
  place n t r fun l m =>
    let b : P3 := (((0,i),(j,0)),((0,k),(l,m)))
    let a : P3 :=
      (((z.1.1.1,3+y.1.1.2+z.1.1.2-2*i),
        (y.1.2.1+z.1.2.1-2*j,z.1.2.2)),
       ((z.2.1.1,y.2.1.2+z.2.1.2-2*k),
        (4+y.2.2.1+z.2.2.1-2*l,8+z.2.2.2-2*m)))
    !keep (a,b)

private def runCase (y : P3) (a b c d : Nat) : Bool :=
  upto (fun i => upto (fun j =>
    decide (3 < b-i-j) ||
    upto (fun l => upto (fun m =>
      sweep y (((a,i),(j,l)),((b-i-j,m),(c-l-m,d)))) (c-l)) c)
    (min 3 (b-i))) (min 3 b)

private def checked (y : P3) :=
  sweep y star1 && sweep y star2 && sweep y star3 &&
  runCase y 6 0 0 6 && runCase y 2 0 7 3 &&
  runCase y 4 1 2 5 && runCase y 2 2 4 4 &&
  runCase y 0 3 6 3 && runCase y 2 4 1 5 &&
  runCase y 0 5 3 4 && runCase y 0 7 0 5

set_option maxHeartbeats 1500000 in
private theorem same : checked star1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem different : checked star2 = true := by decide +kernel


private theorem upto_spec {g : Nat → Bool} {n v : Nat} (h : upto g n = true)
    (hv : v ≤ n) : g v = true := by
  induction n with
  | zero => obtain rfl : v = 0 := by omega
            exact h
  | succ n ih =>
    rw [upto,Bool.and_eq_true] at h
    by_cases e : v=n+1
    · rw [e]; exact h.1
    exact ih h.2 (by omega)

private theorem cap_le {a b x y z : Nat} (hf : bound a b x y z) :
    b ≤ cap x y z := by
  unfold bound at hf
  unfold cap
  omega

private theorem place_spec {c r v n : Nat} {f : Nat → Nat → Bool}
    (h : place n c r f = true) (hv : v ≤ c) (hn : v ≤ n) (hr : n ≤ v+r) :
    f v (n-v) = true := by
  simp only [place,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  have := upto_spec (v:=v) h (by omega)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at this
  exact this.resolve_left (by omega)

private theorem runCase_spec {y z : P3}
    (hc : runCase y (c30 z) (c31 z) (c32 z) (c33 z) = true)
    (h₁ : z.1.1.2 ≤ 3) (h₂ : z.1.2.1 ≤ 3) (h₃ : z.2.1.1 ≤ 3) :
    sweep y z = true := by
  unfold runCase c30 c31 c32 c33 at hc
  have a := upto_spec hc (v:=z.1.1.2) (by grind)
  have b := upto_spec a (v:=z.1.2.1) (by grind)
  have e : z.1.1.2 + z.1.2.1 + z.2.1.1 - z.1.1.2 - z.1.2.1 = z.2.1.1 := by grind
  simp only [e, Bool.or_eq_true, decide_eq_true_eq] at b
  have c := upto_spec (b.resolve_left (Nat.not_lt.mpr h₃)) (v:=z.1.2.2) (by grind)
  have d := upto_spec c (v:=z.2.1.2) (by grind)
  rw [show z.1.2.2 + z.2.1.2 + z.2.2.1 - z.1.2.2 - z.2.1.2 = z.2.2.1 by grind] at d
  exact d

private theorem twelve {a b c d : Nat} (hv : a+2*b+4*c+8*d=54)
    (hw : a+b+c+d=12) (hs : 54 ≤ 9*a+10*b+6*c) (ht : 6 ≤ 3*a+2*b) :
    (a=6 ∧ b=0 ∧ c=0 ∧ d=6) ∨ (a=2 ∧ b=0 ∧ c=7 ∧ d=3) ∨
    (a=4 ∧ b=1 ∧ c=2 ∧ d=5) ∨ (a=2 ∧ b=2 ∧ c=4 ∧ d=4) ∨
    (a=0 ∧ b=3 ∧ c=6 ∧ d=3) ∨ (a=2 ∧ b=4 ∧ c=1 ∧ d=5) ∨
    (a=0 ∧ b=5 ∧ c=3 ∧ d=4) ∨ (a=0 ∧ b=7 ∧ c=0 ∧ d=5) := by
  have : d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · have hc : c=7 ∨ c=6 := by omega
    rcases hc with rfl|rfl
    · right;left; omega
    · right;right;right;right;left; omega
  · have hc : c=4 ∨ c=3 := by omega
    rcases hc with rfl|rfl
    · right;right;right;left; omega
    · right;right;right;right;right;right;left; omega
  · have hc : c=2 ∨ c=1 ∨ c=0 := by omega
    rcases hc with rfl|rfl|rfl
    · right;right;left; omega
    · right;right;right;right;right;left; omega
    · right;right;right;right;right;right;right; omega
  · left; omega

private theorem all_sweep {y z : P3} (hc : checked y = true) (hz : row z)
    (hw : size3 z ≤ 12) : sweep y z = true := by
  simp only [checked,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hd⟩,he⟩,hf⟩,hg⟩,hh⟩,hi⟩,hj⟩,hk⟩,hl⟩ := hc
  obtain ⟨hv,hn,hs,ht,h₁,h₂⟩ := hz
  by_cases eq : size3 z = 11
  · rcases h₁ eq with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hd
  have we {a : Nat} (h : 11 ≤ a) (g : a ≤ 12) (k : a ≠ 11) : a = 12 := by omega
  have e : size3 z = 12 := we hn hw eq
  obtain ⟨u,v,w⟩ := h₂ e
  apply runCase_spec _ u v w
  rcases twelve hv e hs ht with r|r|r|r|r|r|r|r
  · rw [r.1,r.2.1,r.2.2.1,r.2.2.2]; exact he
  · rw [r.1,r.2.1,r.2.2.1,r.2.2.2]; exact hf
  · rw [r.1,r.2.1,r.2.2.1,r.2.2.2]; exact hg
  · rw [r.1,r.2.1,r.2.2.1,r.2.2.2]; exact hh
  · rw [r.1,r.2.1,r.2.2.1,r.2.2.2]; exact hi
  · rw [r.1,r.2.1,r.2.2.1,r.2.2.2]; exact hj
  · rw [r.1,r.2.1,r.2.2.1,r.2.2.2]; exact hk
  · rw [r.1,r.2.1,r.2.2.1,r.2.2.2]; exact hl

private theorem walk {i j k l m u v w t r n : Nat}
    (hi : i ≤ u) (hj : j ≤ v) (hk : k ≤ w) (hl : l ≤ t) (hm : m ≤ r)
    (hn : n = i+j+k+l+m)
    (f : Nat → Nat → Nat → Nat → Nat → Bool)
    (h :
      (place n u (v+w+t+r) fun i n =>
       place n v (w+t+r) fun j n =>
       place n w (t+r) fun k n =>
       place n t r fun l m => f i j k l m) = true) :
    f i j k l m = true := by
  have h1 := place_spec h hi (by omega) (by omega)
  have h2 := place_spec h1 hj (by omega) (by omega)
  have h3 := place_spec h2 hk (by omega) (by omega)
  have h4 := place_spec h3 hl (by omega) (by omega)
  rw [show n-i-j-k-l = m by omega] at h4
  exact h4

private theorem both_zero {a b z : Nat} (h : bound a b 0 0 z) : a=z ∧ b=0 := by
  unfold bound at h
  omega

private theorem determines {a b x y z : Nat} (h : bound a b x y z) :
    x+y+z-2*b = a := by unfold bound at h; omega

private theorem size_right {a b y z : P3}
    (hf : flags3 a b star1 y z) (hy : size3 y = 11)
    (hp : loose (a,b)) :
    size3 z + 1 = size3 b := by
  have hv := flags_width hf
  have ha : size3 a + size3 b = 21 := by
    have h := hp.2.1
    simp only [c40,c41,c42,c43,c44,size3,c30,c31,c32,c33] at h ⊢
    grind
  have aux {a b c : Nat} (h : a+2*b=11+11+c) (e : a+b=21) : c+1=b := by omega
  apply aux _ ha
  rw [hy, show size3 star1 = 11 by decide] at hv
  exact hv

private theorem shrink {a b y z : P3} (h : sweep y z = true)
    (hf : flags3 a b star1 y z)
    (hy : size3 y = 11)
    (h₀ : y.1.1.1 = 0) (h₃ : y.1.2.2 = 0) (h₄ : y.2.1.1 = 0)
    (h₇ : y.2.2.2 = 4) (hp : loose (a,b)) : False := by
  have hn := size_right hf hy hp
  obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7⟩ := hf
  rw [h₀] at z0
  rw [h₃] at z3
  rw [h₄] at z4
  rw [h₇] at z7
  obtain ⟨ea,eb⟩ := both_zero z0
  obtain ⟨ec,ed⟩ := both_zero z3
  obtain ⟨ee,ef⟩ := both_zero z4
  have n : size3 z+1 =
     b.1.1.2+b.1.2.1+b.2.1.2+b.2.2.1+b.2.2.2 := by
    rw [hn]
    simp only [size3,c30,c31,c32,c33,eb,ed,ef,Nat.zero_add,Nat.add_zero,Nat.add_assoc]
  let go (i j k l m : Nat) :=
    !keep (
      (((z.1.1.1,3+y.1.1.2+z.1.1.2-2*i),
        (y.1.2.1+z.1.2.1-2*j,z.1.2.2)),
       ((z.2.1.1,y.2.1.2+z.2.1.2-2*k),
        (4+y.2.2.1+z.2.2.1-2*l,8+z.2.2.2-2*m))),
       (((0,i),(j,0)),((0,k),(l,m))))
  have he := walk (cap_le z1) (cap_le z2) (cap_le z5) (cap_le z6)
    (cap_le z7) n go h
  have t1 := determines z1
  have t2 := determines z2
  have t5 := determines z5
  have t6 := determines z6
  have t7 := determines z7
  simp only [star1, Nat.zero_add, Nat.reduceAdd] at t1 t2 t5 t6 t7
  unfold go at he
  rw [← ea, ← ec, ← ee, t1,t2,t5,t6,t7] at he
  have hh := keep_pass hp
  have hbb : b = (((0,b.1.1.2),(b.1.2.1,0)),((0,b.2.1.2),(b.2.2.1,b.2.2.2))) := by
    ext <;> simp [eb,ed,ef]
  change (!keep (a, (((0,b.1.1.2),(b.1.2.1,0)),((0,b.2.1.2),(b.2.2.1,b.2.2.2))))) = true at he
  rw [← hbb,hh] at he
  contradiction

theorem exclude_canonical {a b z : P3} (hp : loose (a,b)) (hz : row z)
    (hw : size3 z ≤ 12)
    (hf : flags3 a b star1 star1 z ∨ flags3 a b star1 star2 z) : False := by
  rcases hf with h|h
  · exact shrink (all_sweep same hz hw) h rfl rfl rfl rfl rfl hp
  · exact shrink (all_sweep different hz hw) h rfl rfl rfl rfl rfl hp

end Ternary.Support
