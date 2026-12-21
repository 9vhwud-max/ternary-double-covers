import Ternary.SpanJoint

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d} {u : Box d}
  {a : Fin 6} {M : Fin 5 → Fin 5}
variable {v : Fin 5 → Fin 3} {e : Box d}

private theorem away (cut : Skip x t (f 0) (f 1) (f 3)) : Remote x t f := by
  intro i n
  have m : edge (axis t i) (axis x i) ≠ 0 := fun e =>
    ((cut i).mp e).elim (n _) (fun o => o.elim (n _) (n _))
  unfold edge at *;omega

private theorem place (s : Start x b c f v y) (w : Wheel L x b f) (mt : t ∈ L)
    (cut : Skip x t (f 0) (f 1) (f 3)) (p : ∀ i, Mid i → Ink x b c t (f i) (v i)) :
    t ∈ atPoint L y := by
  have out (i : Fin 5) (hi : i=2 ∨ i=4) : edge (axis t (f i)) (axis x (f i)) = 1 := by
    have n : edge (axis t (f i)) (axis x (f i)) ≠ 0 := by
      intro z
      rcases (cut _).mp z with eq|eq|eq <;> have := w.inj _ _ eq <;> omega
    unfold edge at *;omega
  let u := flank v 0 0
  have q : Plot x b c f u y := by
    refine ⟨?_,fun i n => s.2.2 _ (n _) (n _) (n _)⟩
    intro i
    by_cases m : Mid i
    · rw [s.2.1 i m]
      unfold Mid at m; simp [u,flank,show i≠2 by omega,show i≠4 by omega]
    unfold Mid at m
    rcases (show i=2 ∨ i=4 by omega) with rfl|rfl
    · exact s.ext w _ (.inl rfl)
    exact s.ext w _ (.inr rfl)
  apply q.hit mt (away cut)
  intro i;rcases fiveCases i with rfl|rfl|rfl|rfl|rfl
  · exact p 0 (by unfold Mid;decide)
  · exact p 1 (by unfold Mid;decide)
  · exact out _ (.inl rfl)
  · exact p 3 (by unfold Mid;decide)
  exact out _ (.inr rfl)


private theorem twinSide (z : Rim.Twins t u (f 0) (f 1) (f 3)) :
    ∃ j, Mid j ∧ isPair (axis t (f j)) = 0 ∧ isPair (axis u (f j)) = 0 ∧
    ∀ i, Mid i → i ≠ j → isPair (axis t (f i)) = 1 ∧ isPair (axis u (f i)) = 1 := by
  obtain ⟨a,b,c,n⟩ := z
  have m (s : Side) : (Rim.bit s).toNat = isPair s := by cases s <;> rfl
  have l (s : Side) : isPair s ≤ 1 := by cases s <;> simp [isPair]
  have p := l (axis t (f 0));have q := l (axis t (f 1));have r := l (axis t (f 3))
  replace a := congrArg Bool.toNat a
  replace b := congrArg Bool.toNat b
  replace c := congrArg Bool.toNat c
  simp only [m] at a b c n
  by_cases h : isPair (axis t (f 0)) = 0
  · refine ⟨0,.inl rfl,h,by omega,?_⟩
    rintro i (rfl|rfl|rfl) e <;> omega
  by_cases k : isPair (axis t (f 1)) = 0
  · refine ⟨1,.inr (.inl rfl),k,by omega,?_⟩
    rintro i (rfl|rfl|rfl) e <;> omega
  refine ⟨3,.inr (.inr rfl),by omega,by omega,?_⟩
  rintro i (rfl|rfl|rfl) e <;> omega

theorem twinSpan (h : Peak L x b c) (w : Wheel L x b f)
    (kt : Skip x t (f 0) (f 1) (f 3)) (ku : Skip x u (f 0) (f 1) (f 3))
    (mt : t ∈ atPoint L (flip b (flip b (flip b x (f 0)) (f 1)) (f 3)))
    (mu : u ∈ atPoint L (flip c (flip c (flip c x (f 0)) (f 1)) (f 3)))
    (tw : Rim.Twins t u (f 0) (f 1) (f 3)) :
    (Aligned x b c t u f → Spans L x b c f) ∧
    (Clear3 L x b c f → Shaded L x b c f) := by
  obtain ⟨j,m,a,z,r⟩ := twinSide tw
  have l : f j=f 0 ∨ f j=f 1 ∨ f j=f 3 := by rcases m with e|e|e <;> simp [e]
  have p : Ink x b c t (f j) 1 := ringMark mt (w.sep (by decide)) (w.sep (by decide)) (w.sep (by decide)) _ l
  have q : Ink x b c u (f j) 2 := ringMark mu (w.sep (by decide)) (w.sep (by decide)) (w.sep (by decide)) _ l
  have et := (Carrier.marked.mp mt).1
  have eu := (Carrier.marked.mp mu).1
  refine ⟨fun d => glued h w et eu kt ku (away kt) (away ku) d j p q r,?_⟩
  intro light;apply shaded h w light
  intro v hv y s
  rcases hv j with e|e
  · refine ⟨t,place s w et kt ?_,kt,j,a⟩
    intro i hi
    by_cases eq : i=j
    · rw [eq,e];exact p
    exact ink_of_both h (w.gold i) ⟨(exactKey w kt).on3 i hi,(r i hi eq).1⟩ (hv i)
  refine ⟨u,place s w eu ku ?_,ku,j,z⟩
  intro i hi
  by_cases eq : i=j
  · rw [eq,e];exact q
  exact ink_of_both h (w.gold i) ⟨(exactKey w ku).on3 i hi,(r i hi eq).2⟩ (hv i)

theorem mixShade (h : Peak L x b c) (w : Wheel L x b f)
    (n : ¬Spans L x b c f) (light : Clear3 L x b c f)
    (low : Rim.weight L x b c (f 0) (f 1) (f 3) < 32) : Shaded L x b c f := by
  rcases wing_cases h w (fun a => n (a.span h w)) with q|⟨_,t,u,d,kt,ku,mt,mu⟩
  · exact shadeThin h w light q
  have tw := (Rim.cost h.cov h.cap h.pair h.five h.rb h.rc h.qb h.qc
    (w.gold 0) (w.gold 1) (w.gold 3) (w.sep (by decide)) (w.sep (by decide))
    (w.sep (by decide)) (w.arc 0).1 (w.arc 1).2 (w.arc 3).2 kt ku d mt mu).2 low
  exact (twinSpan h w kt ku mt mu tw).2 light

theorem sixMixed (h : Peak L x b c) (w : Wheel L x b f)
    (n : ∀ i, ¬Spans L x b c (rot f i)) (light : ∀ i, Clear3 L x b c (rot f i))
    (low : ∀ i, let g := rot f i; Rim.weight L x b c (g 0) (g 1) (g 3) < 32) :
    ∃ D : List (Box d), D.Nodup ∧ (∀ t ∈ D, t ∈ L ∧ NewBox x b c t f) ∧ 6 ≤ D.length :=
  sixNew h w n (fun r => mixShade h (w.spin r) (n r) (light r) (low r))

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
