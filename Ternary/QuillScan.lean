import Ternary.CedarSweep

/-! Packed reconstruction for a cut with three faces of size 22.
All shortcuts are necessary conditions, proved in the accompanying modules. -/
namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


def big (a b : Nat) : Nat :=
  let s := a+Cedar.guard-b
  let t := s &&& Cedar.guard
  b + (s &&& (t-t/128))

def half (s : Nat) := ((s+1334440654591915542993625911497130241)/2) &&& 169473963133173273960190490760135540607

def start (x y z : Nat) := big (big x y) (big z (half (x+y+z)))

def m0 (h : Nat) := (h &&& 1324055902416102970674609367438786815)%255
def m1 (h : Nat) := (h &&& 5192217631581220737344928932233215)%255
def m2 (h : Nat) := (h &&& 79228162495817593524129366015)%255
def m3 (h : Nat) := (h &&& 18446744073709551615)%255

def light (h : Nat) :=
  let n := h % 255
  decide (n ≤ 41) &&
  decide (m0 h ≤ 16) &&
  decide (m1 h ≤ 16) &&
  decide (m2 h ≤ 16) &&
  decide (m3 h ≤ 16) &&
  decide (4*n ≤ 103 + m0 h + m1 h + m2 h + m3 h)

def restore (t : Nat) : P4 :=
  (((((t / 1)%256,(t / 256)%256),
  ((t / 65536)%256,(t / 16777216)%256)),
  (((t / 4294967296)%256,(t / 1099511627776)%256),
  ((t / 281474976710656)%256,(t / 72057594037927936)%256))),
  ((((t / 18446744073709551616)%256,(t / 4722366482869645213696)%256),
  ((t / 1208925819614629174706176)%256,(t / 309485009821345068724781056)%256)),
  (((t / 79228162514264337593543950336)%256,(t / 20282409603651670423947251286016)%256),
  ((t / 5192296858534827628530496329220096)%256,(t / 1329227995784915872903807060280344576)%256))))

def bill (x : Grid) : Nat :=
  let a := x.1
  let b := x.2
  181*c40 a + 122*(c41 a+c40 b) + 68*(c42 a+c41 b) + 24*(c43 a+c42 b)

def audit (x : Grid) :=
  decide (1374 ≤ bill x) && survey false x

def done (u h : Nat) := audit (restore (2*h-u),restore (u-h))

def options : List (Nat × Nat) := [
  (0,1),
  (1,256),
  (2,65536),
  (3,4294967296),
  (4,18446744073709551616),
  (5,16777216),
  (6,1099511627776),
  (7,281474976710656),
  (8,4722366482869645213696),
  (9,1208925819614629174706176),
  (10,79228162514264337593543950336),
  (11,72057594037927936),
  (12,309485009821345068724781056),
  (13,20282409603651670423947251286016),
  (14,5192296858534827628530496329220096),
  (15,1329227995784915872903807060280344576)]

def sizeCap (k : Nat) := if k < 1 then 1 else if k < 2 then 5 else if k < 3 then 11 else if k < 4 then 15 else 16

/-- Add the least remaining support in increasing rank order. -/
def explore : Nat → Nat → Nat → Nat → Bool
  | 0, u, h, _ => light h && done u h
  | n+1, u, h, b => light h &&
    let k := (103 + m0 h + m1 h + m2 h + m3 h - 4*(h%255)) / (n+1)
    ((options.take (sizeCap k)).drop b).any fun t =>
     sub (h + t.2) u && explore n u (h + t.2) t.1

def test (x y z : Nat) :=
  let h := start x y z
  explore (41 - h%255) (x+y+z) h 0


/-- Reordering only. Each of the 345 indexed entries is still supplied by Cedar. -/
def item (j : Nat) := cardAt ((0x24128984e28148a8562c168b85e30188c866341a8d86e381c8e8763c1e8f87e40209088644229188e4824928964c269389e5028948a6542a958ae582c968b65c2e978be6030988c66432998ce68349a8d66c369b8de70389c8e6743a9d8ee783c9e8f67c3e9f8fe8040a09068442a190e8844a29168c46a391e9048a4926944aa592e984ca6936ac56ab95eb058ac966b45aad96eb85cae976bc5eaf97ec060b0986c462b198ec864b2996cc66b399ed068b49a6d46ab59aed86cb69b6dc6eb79bee070b89c6e472b99cee874ba9d6ec76bb9def078bc9e6f47abd9eef87cbe9f6fc7ebf9ff0080c0a070482c1a0f0884c2a1600008080604028180e0804828160c068381e100884826140a8582e180c868361c0e8783e201088846a050a8946a452a994ea854aa9570c86c3a1f1088c4a27148ac5a2f188cc6a371c8ec7a3f2090c8a472894caa572c96cba5f3098cca67349acda6f389ccea773c9ecfa7f49a552e994da753ea151a954ea940a0d0a8744a2a713a9e4fc924b2693d56ad57ac51a8f48 >>> (9*j)) % 512)

def slot (a : P4) := (0x3020140c150b05c30190d06c381d0f07c4000008081e10088482614108884624128984e28148a8562c168b85e30188c866341a8d86e3803820120a1c8e8763c1e8f87e40209088644229188e4824928964c269389e5040a09068442a190e8844a29168c46a391e9048a4926944aa592e984ca69369c4ea793ea050a8946a452a994ea854aa956ac56ab95eb058ac966b45aad96eb85cae976bc5eaf97ec060b0986c462b198ec864b2996cc66b399ed068b49a6d46ab59aed86cb69b6dc6eb79bee028948a6542a958ae582c968b65c058301a0e70b89c6e472b99cee874ba9d6ec76bb9def078bc9e6f47abd9eef87cbe9f6fc7ebf9ff0080c0a070482c1a0f0884c2a170c86c3a1f1088c4a27148ac5a2f188cc6a371c8ec7a3f2090c8a472492c9a4f2894caa572c96cba5f3098cca67349acda6f389ccea773c9ecfa7f40a0d0a8744a2d1a8f48a4d2a974ca6d3a9f50a8d4aa754aad5aaf582e978be6030988c66432998ce68349a8d66c369b8de70389c8e6743a9d8ee783c9e8f67c3e9f8fe80 >>> (9*(mask a).log2)) % 512

def badges : List (P4 × Nat) := [
  (((((0,0),(0,0)),((0,3),(4,1))),(((3,0),(0,5)),((0,2),(0,4)))), 345),
  (((((0,0),(0,0)),((0,3),(4,0))),(((3,0),(0,5)),((0,3),(0,4)))), 321),
  (((((0,0),(0,0)),((0,3),(4,0))),(((3,0),(0,4)),((0,4),(0,4)))), 297),
  (((((0,0),(0,0)),((0,3),(4,0))),(((3,0),(0,5)),((0,0),(3,4)))), 273),
  (((((0,0),(0,0)),((0,3),(4,0))),(((3,0),(0,4)),((0,0),(4,4)))), 249),
  (((((0,0),(0,0)),((0,3),(4,0))),(((3,0),(0,5)),((2,0),(0,5)))), 225),
  (((((0,0),(0,0)),((0,3),(4,0))),(((3,0),(2,3)),((0,0),(2,5)))), 201),
  (((((0,0),(0,0)),((0,3),(4,0))),(((3,2),(0,3)),((0,2),(0,5)))), 177),
  (((((0,0),(0,4)),((2,0),(0,0))),(((3,0),(0,0)),((0,5),(4,4)))), 153),
  (((((0,0),(0,0)),((0,0),(4,4))),(((3,3),(0,2)),((0,2),(0,4)))), 129),
  (((((0,0),(0,0)),((0,0),(4,0))),(((3,3),(0,4)),((0,4),(0,4)))), 117),
  (((((0,0),(0,0)),((0,0),(4,4))),(((3,3),(0,0)),((0,0),(4,4)))), 105),
  (((((0,0),(0,0)),((0,3),(3,0))),(((3,0),(0,5)),((3,0),(0,5)))), 93),
  (((((0,0),(0,4)),((2,0),(0,0))),(((3,0),(0,0)),((2,3),(3,5)))), 81),
  (((((0,0),(0,0)),((0,0),(0,6))),(((7,1),(1,1)),((1,0),(0,5)))), 69),
  (((((0,0),(0,0)),((0,0),(0,6))),(((9,0),(0,2)),((0,0),(0,5)))), 57),
  (((((0,0),(0,0)),((0,0),(2,5))),(((9,0),(0,0)),((0,0),(0,6)))), 45),
  (((((2,0),(0,0)),((0,0),(0,5))),(((0,3),(3,0)),((4,0),(0,5)))), 33),
  (((((2,0),(0,0)),((0,0),(4,0))),(((0,4),(0,4)),((0,4),(0,4)))), 21),
  (((((0,0),(0,0)),((0,0),(0,5))),(((3,3),(3,0)),((3,0),(0,5)))), 15),
  (((((0,0),(0,0)),((0,0),(0,8))),(((9,0),(0,0)),((0,0),(0,5)))), 11),
  (((((2,0),(0,0)),((0,0),(0,6))),(((8,0),(0,0)),((0,0),(0,6)))), 7),
  (((((2,0),(0,0)),((0,0),(4,2))),(((0,4),(0,2)),((0,2),(2,4)))), 3)]

def strip (x i a b : Nat) := (List.range (b-a)).any fun j =>
  test x (item i) (item (a+j))

def band (x a b : Nat) := (List.range (b-a)).any fun i =>
  strip x (a+i) 0 (a+i+1)

def EmptyStrip (x i a b : Nat) : Prop :=
  ∀ j, a ≤ j → j < b → test x (item i) (item j) = false

def EmptyBand (x a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → EmptyStrip x i 0 (i+1)

variable {x i a b c : Nat}

theorem strip_ok (w : strip x i a b = false) : EmptyStrip x i a b := by
  intro j l r
  have t := List.any_eq_false.mp w (j-a) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le l] using t

theorem band_ok (w : band x a b = false) : EmptyBand x a b := by
  intro i l r
  have t := List.any_eq_false.mp w (i-a) (List.mem_range.mpr (by omega))
  apply strip_ok
  simpa [Nat.add_sub_of_le l] using t

theorem EmptyStrip.join (l : EmptyStrip x i a b) (r : EmptyStrip x i b c) :
    EmptyStrip x i a c :=
  fun j u v => if h : j < b then l j u h else r j (by omega) v

theorem EmptyBand.single (h : EmptyStrip x i 0 (i+1)) : EmptyBand x i (i+1) := by
  intro j l u
  rwa [show j=i by omega]

theorem EmptyBand.join (l : EmptyBand x a b) (r : EmptyBand x b c) :
    EmptyBand x a c :=
  fun j u v => if h : j < b then l j u h else r j (by omega) v

end Ternary.Quill
