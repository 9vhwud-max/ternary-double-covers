import Ternary.ThornTails

/-! Individual entries and three types of sums in the same word. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

variable {a b : Mat} {x : Col}

theorem Mat.plusID (a b : Mat) : (a.plus b).id = a.id+b.id := by
  simp only [Mat.id,Mat.plus,Col.id,Col.plus]
  omega

theorem Mat.plusTotal (a b : Mat) : (a.plus b).tot = a.tot+b.tot := by
  simp only [Mat.tot,Mat.plus,Col.tot,Col.plus]
  omega

theorem Mat.plusWeight (a b : Mat) : (a.plus b).weight = a.weight+b.weight := by
  simp only [Mat.weight,Mat.plus,Col.weight,Col.plus]
  omega

theorem Band.plusID (a b : Band) : (a.plus b).id = a.id+b.id := by
  simp only [Band.id,Band.plus,Col.id,Col.plus]
  omega

theorem Mat.order {x y : Mat} : x.ltEq y = true ↔
  x.a.z ≤ y.a.z ∧
  x.a.o ≤ y.a.o ∧
  x.a.t ≤ y.a.t ∧
  x.a.h ≤ y.a.h ∧
  x.b.z ≤ y.b.z ∧
  x.b.o ≤ y.b.o ∧
  x.b.t ≤ y.b.t ∧
  x.b.h ≤ y.b.h ∧
  x.c.z ≤ y.c.z ∧
  x.c.o ≤ y.c.o ∧
  x.c.t ≤ y.c.t ∧
  x.c.h ≤ y.c.h ∧
  x.d.z ≤ y.d.z ∧
  x.d.o ≤ y.d.o ∧
  x.d.t ≤ y.d.t ∧
  x.d.h ≤ y.d.h := by
  simp [Mat.ltEq,Col.ltEq,and_assoc]

theorem Mat.up {x y z : Mat} (a : x.ltEq y=true) (b : y.ltEq z=true) : x.ltEq z=true := by
  simp only [Mat.order] at *
  omega

theorem Mat.smallID (h : a.ltEq b = true) : a.id ≤ b.id := by
  simp only [Mat.order] at h
  simp only [Mat.id,Col.id]
  omega

theorem Band.smallID {a b : Band} (h : a.ltEq b = true) : a.id ≤ b.id := by
  simp only [Band.ltEq,Col.ltEq,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [Band.id,Col.id]
  omega

def digit (k : Nat) (f : Mat) := (f.id / k)%256

private def coin (x y : Nat) := x+256*y

private theorem expand_id (c : Mat) : c.id =
    (coin c.a.z (coin c.a.o (coin c.a.t (coin c.a.h (coin c.b.z (coin c.b.o (coin c.b.t (coin c.b.h (coin c.c.z (coin c.c.o (coin c.c.t (coin c.c.h (coin c.d.z (coin c.d.o (coin c.d.t (coin c.d.h 0)))))))))))))))) := by
  simp only [coin,Mat.id,Col.id]
  omega

private theorem drop_one {x : Nat} (t : x < 256) (y z : Nat) :
    coin x y / (256*z) = y/z := by
  rw [coin,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt t,Nat.zero_add]

private theorem keep_one {x : Nat} (h : x < 256) (y : Nat) :
    coin x y % 256 = x := by
  rw [coin,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

private theorem allSmall (c : Mat) (p : c.tot < 256) :
    c.a.z < 256 ∧
    c.a.o < 256 ∧
    c.a.t < 256 ∧
    c.a.h < 256 ∧
    c.b.z < 256 ∧
    c.b.o < 256 ∧
    c.b.t < 256 ∧
    c.b.h < 256 ∧
    c.c.z < 256 ∧
    c.c.o < 256 ∧
    c.c.t < 256 ∧
    c.c.h < 256 ∧
    c.d.z < 256 ∧
    c.d.o < 256 ∧
    c.d.t < 256 ∧
    c.d.h < 256 := by
  simp only [Mat.tot,Col.tot] at p
  omega

/-- A digit is linear even for a total as large as 198. -/
theorem money {k : Nat} (h : k ∈ lanes) (p : (a.plus b).tot < 256) :
    digit k (a.plus b) = digit k a + digit k b := by
  have e := Mat.plusTotal a b
  have w : a.tot < 256 := by omega
  have v : b.tot < 256 := by omega
  simp only [lanes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have key (c : Mat) (q : c.tot < 256) : digit 79228162514264337593543950336 c = c.d.z := by
      obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_,_,_⟩ := allSmall c q
      change digit (256*(256*(256*(256*(256*(256*(256*(256*(256*(256*(256*(256*1)))))))))))) c = _
      rw [digit,expand_id,drop_one h0,drop_one h1,drop_one h2,drop_one h3,drop_one h4,drop_one h5,drop_one h6,drop_one h7,drop_one h8,drop_one h9,drop_one h10,drop_one h11,Nat.div_one,keep_one h12]
    rw [key _ p,key _ w,key _ v]
    rfl
  · have key (c : Mat) (q : c.tot < 256) : digit 281474976710656 c = c.b.t := by
      obtain ⟨h0,h1,h2,h3,h4,h5,h6,_,_,_,_,_,_,_,_,_⟩ := allSmall c q
      change digit (256*(256*(256*(256*(256*(256*1)))))) c = _
      rw [digit,expand_id,drop_one h0,drop_one h1,drop_one h2,drop_one h3,drop_one h4,drop_one h5,Nat.div_one,keep_one h6]
    rw [key _ p,key _ w,key _ v]
    rfl
  · have key (c : Mat) (q : c.tot < 256) : digit 4722366482869645213696 c = c.c.o := by
      obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,_,_,_,_,_,_⟩ := allSmall c q
      change digit (256*(256*(256*(256*(256*(256*(256*(256*(256*1))))))))) c = _
      rw [digit,expand_id,drop_one h0,drop_one h1,drop_one h2,drop_one h3,drop_one h4,drop_one h5,drop_one h6,drop_one h7,drop_one h8,Nat.div_one,keep_one h9]
    rw [key _ p,key _ w,key _ v]
    rfl
  · have key (c : Mat) (q : c.tot < 256) : digit 4294967296 c = c.b.z := by
      obtain ⟨h0,h1,h2,h3,h4,_,_,_,_,_,_,_,_,_,_,_⟩ := allSmall c q
      change digit (256*(256*(256*(256*1)))) c = _
      rw [digit,expand_id,drop_one h0,drop_one h1,drop_one h2,drop_one h3,Nat.div_one,keep_one h4]
    rw [key _ p,key _ w,key _ v]
    rfl
  · have key (c : Mat) (q : c.tot < 256) : digit 1208925819614629174706176 c = c.c.t := by
      obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_,_,_,_,_⟩ := allSmall c q
      change digit (256*(256*(256*(256*(256*(256*(256*(256*(256*(256*1)))))))))) c = _
      rw [digit,expand_id,drop_one h0,drop_one h1,drop_one h2,drop_one h3,drop_one h4,drop_one h5,drop_one h6,drop_one h7,drop_one h8,drop_one h9,Nat.div_one,keep_one h10]
    rw [key _ p,key _ w,key _ v]
    rfl
  · have key (c : Mat) (q : c.tot < 256) : digit 20282409603651670423947251286016 c = c.d.o := by
      obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_,_⟩ := allSmall c q
      change digit (256*(256*(256*(256*(256*(256*(256*(256*(256*(256*(256*(256*(256*1))))))))))))) c = _
      rw [digit,expand_id,drop_one h0,drop_one h1,drop_one h2,drop_one h3,drop_one h4,drop_one h5,drop_one h6,drop_one h7,drop_one h8,drop_one h9,drop_one h10,drop_one h11,drop_one h12,Nat.div_one,keep_one h13]
    rw [key _ p,key _ w,key _ v]
    rfl
  · have key (c : Mat) (q : c.tot < 256) : digit 1099511627776 c = c.b.o := by
      obtain ⟨h0,h1,h2,h3,h4,h5,_,_,_,_,_,_,_,_,_,_⟩ := allSmall c q
      change digit (256*(256*(256*(256*(256*1))))) c = _
      rw [digit,expand_id,drop_one h0,drop_one h1,drop_one h2,drop_one h3,drop_one h4,Nat.div_one,keep_one h5]
    rw [key _ p,key _ w,key _ v]
    rfl
  · have key (c : Mat) (q : c.tot < 256) : digit 1 c = c.a.z := by
      obtain ⟨h0,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := allSmall c q
      change digit 1 c = _
      rw [digit,expand_id,Nat.div_one,keep_one h0]
    rw [key _ p,key _ w,key _ v]
    rfl
  · have key (c : Mat) (q : c.tot < 256) : digit 65536 c = c.a.t := by
      obtain ⟨h0,h1,h2,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := allSmall c q
      change digit (256*(256*1)) c = _
      rw [digit,expand_id,drop_one h0,drop_one h1,Nat.div_one,keep_one h2]
    rw [key _ p,key _ w,key _ v]
    rfl
  · have key (c : Mat) (q : c.tot < 256) : digit 18446744073709551616 c = c.c.z := by
      obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_,_,_,_,_,_,_⟩ := allSmall c q
      change digit (256*(256*(256*(256*(256*(256*(256*(256*1)))))))) c = _
      rw [digit,expand_id,drop_one h0,drop_one h1,drop_one h2,drop_one h3,drop_one h4,drop_one h5,drop_one h6,drop_one h7,Nat.div_one,keep_one h8]
    rw [key _ p,key _ w,key _ v]
    rfl
  · have key (c : Mat) (q : c.tot < 256) : digit 256 c = c.a.o := by
      obtain ⟨h0,h1,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := allSmall c q
      change digit (256*1) c = _
      rw [digit,expand_id,drop_one h0,Nat.div_one,keep_one h1]
    rw [key _ p,key _ w,key _ v]
    rfl
  · have key (c : Mat) (q : c.tot < 256) : digit 5192296858534827628530496329220096 c = c.d.t := by
      obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩ := allSmall c q
      change digit (256*(256*(256*(256*(256*(256*(256*(256*(256*(256*(256*(256*(256*(256*1)))))))))))))) c = _
      rw [digit,expand_id,drop_one h0,drop_one h1,drop_one h2,drop_one h3,drop_one h4,drop_one h5,drop_one h6,drop_one h7,drop_one h8,drop_one h9,drop_one h10,drop_one h11,drop_one h12,drop_one h13,Nat.div_one,keep_one h14]
    rw [key _ p,key _ w,key _ v]
    rfl

end Ternary.Thorn
