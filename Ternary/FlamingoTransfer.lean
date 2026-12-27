import Ternary.FlamingoMarks

namespace Ternary.Flamingo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider

/-! Using one fixed exterior throughout the orientation test. -/

section
variable {a b t : Ink}

theorem flipped (L : List (Box d)) (v : Window d) (k : Fin d) (ij : i≠j)
    (a b c : Ink) : half L v j i k b a c=half L v i j k a b c := by
  rw [half,half,tile,tile,children ij]

theorem build_pivot (h : Cell L J v) (hk : k∈J) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hx : axis v i=some x) (hy : axis v j=some y) (hz : axis v k=some z)
    (g : loadAt L v k=3) (d2 : loadAt L (child v k t) i=2)
    (d3 : ∀ u, u≠t → loadAt L (child v k u) j=3 ∧ sizeAt L (child v k u) i j≤8)
    (ra : ∀ b, half L v i j k a b t=0)
    (pa : ∀ u, u≠t → ∀ b, half L v i j k a b u=1) :
    Pivot L (child v k t) i j k := by
  have hq : child (child v k t) i a=tile v i j k a y t := by
    have eq := home hx hy hz
    conv => lhs; rw [←eq,tile_k ik jk,tile_i]
  refine ⟨load_three h hk g t,⟨a,?_,by rw [steady,d2],?_⟩,?_⟩
  · rw [hq]; exact ra y
  · rw [hq]
    obtain ⟨_,_,e⟩ := read_tile ij ik jk v a y t
    constructor
    · intro w; rw [tile_j ij]; exact ra w
    intro u hu w
    rw [e] at hu
    rw [tile_k ik jk,tile_j ij]
    exact pa u (fun q => hu (congrArg some q)) w
  intro u hu
  rw [child_axis] at hu
  rw [child_same]
  exact d3 u (fun q => hu (congrArg some q))

theorem pin_choice (h : Cell L J v) (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (m : Matched L v i j k)
    (p : Gap L v i k t) (q : Gap L v j k t)
    (s : ∀ u, u≠t → sizeAt L (child v k u) i j≤8) :
    Pivot L (child v k t) i j k ∨ Pivot L (child v k t) j i k := by
  obtain ⟨⟨di,dk,ei⟩,⟨dj,_,ej⟩,_⟩ := m
  obtain ⟨x,hx⟩ := h.letter i hi
  obtain ⟨y,hy⟩ := h.letter j hj
  obtain ⟨z,hz⟩ := h.letter k hk
  obtain ⟨ti,fi⟩ := vacancy_lines h hi hk ik di dk ei p
  obtain ⟨tj,fj⟩ := vacancy_lines h hj hk jk dj dk ej q
  have r := center_frame h hi hj hk ij ik jk hx hy dk ti tj
    (fun u hu => ⟨fi u hu,fj u hu,s u hu⟩)
  obtain ⟨fx,fy,fz⟩ := full_base h.exactCover ij ik jk r hx hy hz
    (by rw [h.parity hi,di]) (by rw [h.parity hj,dj])
    (by rw [h.parity hk,dk])
  obtain ⟨_,a,ha⟩ := p
  obtain ⟨_,b,hb⟩ := q
  have base := home hx hy hz
  have a0 : half L v i j k a y t=0 := by
    rw [←base,tile_k ik jk,tile_i,actual h.exactCover] at ha
    omega
  have b0 : half L v i j k x b t=0 := by
    rw [←base,tile_k ik jk,tile_j ij,actual h.exactCover] at hb
    omega
  obtain ⟨_,_,all,_⟩ := r.rigid fx fy fz a0 b0
  obtain ⟨ra,rb,pa|pb⟩ := r.pin fx fy fz a0 b0
  · left
    apply build_pivot h hk ij ik jk hx hy hz dk ti (fun u hu => ⟨fj u hu,s u hu⟩) ra
    intro u hu b
    change pageZ (half L v i j k) u a b=1
    rw [all u hu]; exact pa b
  right
  apply build_pivot (a:=b) h hk ij.symm jk ik hy hx hz dk tj
  · intro u hu; rw [size_comm _ _ ij.symm]; exact ⟨fi u hu,s u hu⟩
  · intro a; rw [flipped _ _ _ ij]; exact rb a
  intro u hu a
  rw [flipped _ _ _ ij]
  change pageZ (half L v i j k) u a b=1
  rw [all u hu]; exact pb a
end

/-! Pay each matched angle on its centre line. -/

section
theorem match_out (h : Cell L J v) (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (m : Matched L v i j k) :
    (∃ t, ¬Matched L (child v k t) i j k) ∧
    ((∃ u, loadAt L (child v k u) k=3 ∧ Swollen L (child v k u) i j) ∨
      ∃ t, Pivot L (child v k t) i j k ∨ Pivot L (child v k t) j i k) := by
  obtain ⟨z,hz⟩ := h.letter k hk
  obtain ⟨⟨di,dk,ei⟩,⟨dj,_,ej⟩,e⟩ := m
  obtain ⟨t,p,q⟩ := coloured hz (cross_gap h hi hk ik di dk ei)
    (cross_gap h hj hk jk dj dk ej) e
  obtain ⟨ti,fi⟩ := vacancy_lines h hi hk ik di dk ei p
  refine ⟨⟨t,?_⟩,?_⟩
  · intro f; have := f.1.1; omega
  by_cases a : ∃ u, u≠t ∧ 8<sizeAt L (child v k u) i j
  · obtain ⟨u,hu,eu⟩ := a
    exact .inl ⟨u,by rw [steady,dk],fi u hu,(vacancy_lines h hj hk jk dj dk ej q).2 u hu,eu⟩
  have b (u : Ink) (hu : u≠t) : sizeAt L (child v k u) i j≤8 :=
    Nat.le_of_not_lt (fun eu => a ⟨u,hu,eu⟩)
  right
  exact ⟨t,pin_choice h hi hj hk ij ik jk ⟨⟨di,dk,ei⟩,⟨dj,dk,ej⟩,e⟩ p q b⟩

theorem some_term {p : Ink → Prop} (e : 0<sum3 (fun a => unitCost (p a))) : ∃ a, p a := by
  apply Classical.byContradiction
  intro g
  have z (a : Ink) : unitCost (p a)=0 := on_false (fun u => g ⟨a,u⟩)
  simp [sum3,z] at e

theorem first_sweep (h : Cell L J v) (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    lineSum k (fun w => unitCost (Matched L w i j k)) v ≤
    2*(lineSum k (fun w => arm L w k*unitCost (Swollen L w i j)) v+
       lineSum k (fun w => unitCost (Pivot L w i j k)) v+
       lineSum k (fun w => unitCost (Pivot L w j i k)) v) := by
  simp only [lineSum]
  by_cases hv : 0<sum3 (fun z => unitCost (Matched L (child v k z) i j k))
  · obtain ⟨z,hz⟩ := some_term hv
    have a := match_out (h.move hk z) hi hj hk ij ik jk hz
    simp only [child_same] at a
    obtain ⟨⟨t,ht⟩,b⟩ := a
    have c := upper3 (fun u => unitCost (Matched L (child v k u) i j k))
      (fun _ => on_bound _) t
    rw [on_false ht] at c
    rcases b with ⟨u,hu,eu⟩|⟨u,pu|pu⟩
    · have d := one3 (fun u => arm L (child v k u) k*
        unitCost (Swollen L (child v k u) i j)) u
      rw [show arm L (child v k u) k=1 by simp [arm,hu],on_true eu] at d
      simp only [sum3] at c d ⊢
      omega
    · have d := one3 (fun u => unitCost (Pivot L (child v k u) i j k)) u
      rw [on_true pu] at d; simp only [sum3] at c d ⊢; omega
    have d := one3 (fun u => unitCost (Pivot L (child v k u) j i k)) u
    rw [on_true pu] at d; simp only [sum3] at c d ⊢; omega
  omega
end

/-! A single pivot can claim each target on the second line. -/

section
theorem pivot_single (ik : i≠k) (ij : i≠j) (_jk : j≠k)
    (h : Pivot L (child v i x) i j k) (p : Pivot L (child v i y) i j k) : x=y := by
  obtain ⟨e,⟨b,hb⟩,f⟩ := h
  rw [child_same] at hb
  obtain ⟨w,_,op⟩ := hb
  obtain ⟨g,_,l⟩ := p
  have bx : b≠x := by intro a; subst b; omega
  have by' : b≠y := by intro a; subst b; omega
  by_cases neq : x=y
  · exact neq
  have r : ∃ z : Ink, some z≠axis v k := by
    cases axis v k with
    | none => exact ⟨0,by decide⟩
    | some t =>
      obtain ⟨z,_,hz,_,_⟩ := other_two t
      exact ⟨z,fun he => hz (Option.some.inj he)⟩
  obtain ⟨z,hz⟩ := r
  have ha (a : Ink) : some z≠axis (child v i a) k := by
    rw [child,axis_put_other _ _ _ _ ik]; exact hz
  have q := open_at op z (ha b)
  obtain ⟨lx,s⟩ := f z (ha x)
  have ly := (l z (ha y)).1
  rw [children ik] at lx ly q s
  rw [size_other _ _ ij,size_comm _ _ ij,size_sum,shuffled _ bx (Ne.symm neq) by',
      lx,q,ly] at s
  omega

theorem second_sweep (ik : i≠k) (ij : i≠j) (jk : j≠k) :
    lineSum i (fun w => unitCost (Pivot L w i j k)) v ≤
    lineSum i (fun w => rim L w i * door L w j k) v := by
  simp only [lineSum]
  by_cases hv : 0<sum3 (fun z => unitCost (Pivot L (child v i z) i j k))
  · obtain ⟨z,hz⟩ := some_term hv
    have zero (a : Ink) (ha : a≠z) : unitCost (Pivot L (child v i a) i j k)=0 :=
      on_false (fun u => ha (pivot_single ik ij jk u hz))
    obtain ⟨a,b,ha,hb,hab⟩ := other_two z
    obtain ⟨t,ht⟩ := hz.2.1
    rw [child_same] at ht
    have w := one3 (fun u => rim L (child v i u) i * door L (child v i u) j k) t
    rw [←ticket,on_true ht] at w
    rw [shuffled _ ha hb hab,zero a ha,zero b hb,on_true hz]; omega
  omega
end

end Ternary.Flamingo
