// Quotient places at exponent 61 over F_(13^j), 5<=j<=8.
// Compile separately for each degree with -DDEGREE=j.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
constexpr int q = 13, J = DEGREE;
static_assert(5 <= J && J <= 8);
constexpr int order(int j) { return j == 0 ? 1 : 13 * order(j - 1); }
constexpr int Q = order(J);
constexpr uint64_t N = uint64_t(Q) * Q + Q + 1;
constexpr int a = J == 5 ? 4 : J == 7 ? 3 : 0;
using U = uint64_t;
using V = uint16_t __attribute__((vector_size(16)));
V frob[J][J];
struct F {
  // F_13[T]/(T^J + a*T - 2).
  V v;
  F(V x) : v(x) {}
  F(int x = 0) : v{} { v[0] = uint16_t(x); }
  static F read(int n) {
    F r;
    for (int i = 0; i < J; i++) {
      r.v[i] = n % q;
      n /= q;
    }
    return r;
  }
  int code() const {
    int n = 0;
    for (int i = J - 1; i >= 0; i--)
      n = q * n + v[i];
    return n;
  }
  bool operator==(F x) const { return !memcmp(&v, &x.v, sizeof(V)); }
  F operator-() const { return F((uint16_t(q) - v) % uint16_t(q)); }
  F operator+(F x) const { return F((v + x.v) % uint16_t(q)); }
  F operator-(F x) const { return F((v + uint16_t(q) - x.v) % uint16_t(q)); }
  F scale(int x) const { return F((v * uint16_t(x)) % uint16_t(q)); }
  F operator*(F x) const {
    // Even the unreduced coefficients fit in 16 bits.
    uint16_t t[16] = {};
    for (int i = 0; i < J; i++) {
      V acc;
      memcpy(&acc, t + i, sizeof(V));
      acc += v[i] * x.v;
      memcpy(t + i, &acc, sizeof(V));
    }
    V l, h;
    memcpy(&l, t, sizeof(V));
    memcpy(&h, t + J, sizeof(V));
    V u = l + uint16_t(2) * h;
    if constexpr (a != 0) {
      for (int i = 1; i < J; i++)
        u[i] += uint16_t((13 - a) * h[i - 1]);
    }
    for (int i = J; i < 8; i++)
      u[i] = 0;
    return F(u % uint16_t(q));
  }
  F pow(U n) const {
    F x = *this, r = 1;
    while (n) {
      if (n & 1)
        r = r * x;
      x = x * x;
      n >>= 1;
    }
    return r;
  }
  F sigma(int n = 1) const {
    V u = {};
    for (int i = 0; i < J; i++)
      u += v[i] * frob[n % J][i];
    return F(u % uint16_t(q));
  }
};
F sq(F x) { return x * x; }
F cube(F x) { return x * x * x; }
F T = F::read(13);
F d = J == 6 ? T : F(2); // cubic extension theta^3=d
void init() {
  // Check the Frobenius orbit of T has exact order J, and
  // that there is no factor of smaller degree.
  F t = T;
  for (int k = 0; k < J; k++) {
    F u = 1;
    for (int i = 0; i < J; i++) {
      frob[k][i] = u.v;
      u = u * t;
    }
    assert(u + t.scale(a) == F(2));
    t = t.pow(13);
  }
  assert(t == T);
  for (int k = 1; k < J; k++)
    assert((T.sigma(k) - T).pow(Q - 1) == F(1));
  assert(!(d.pow((Q - 1) / 3) == F(1)));
}

struct Cubic {
  F a, b, c;
  Cubic operator*(const Cubic &y) const {
    F u = a * y.a, v = b * y.b, w = c * y.c;
    return {u + d * ((b + c) * (y.b + y.c) - v - w),
            (a + b) * (y.a + y.b) - u - v + d * w,
            (a + c) * (y.a + y.c) - u - w + v};
  }
  Cubic pow(U n) const {
    Cubic x = *this, r{1, 0, 0};
    while (n) {
      if (n & 1)
        r = r * x;
      x = x * x;
      n >>= 1;
    }
    return r;
  }
  Cubic sigma(int k) const { return {a.sigma(k), b.sigma(k), c.sigma(k)}; }
  // Norm for J coprime to 3. sigma fixes theta.
  Cubic norm() const {
    auto h = (*this) * sigma(1);
    auto b4 = h * h.sigma(2);
    if constexpr (J == 5)
      return b4 * sigma(4);
    if constexpr (J == 7)
      return (b4 * h.sigma(4)) * sigma(6);
    return b4 * b4.sigma(4);
  }
  int index() const {
    assert(a.code() < 13 && b.code() < 13 && c.code() < 13);
    return a.code() + 13 * b.code() + 169 * c.code();
  }
};
using Sig = array<int, 10>;
Sig eta;
int z;
int logs[2197];
int coeff[10][4][3];
unordered_set<U> bad, control;
bool first[61], second[61 * 61], third[61 * 61 * 61];
Cubic base(int t) { return {t % 13, t / 13 % 13, t / 169}; }
F embed(int t) {
  // For J=6 the constant cubic field is inside F, root T^2.
  return F(t % 13) + sq(T).scale(t / 13 % 13) + T.pow(4).scale(t / 169);
}
int index6(F v) {
  assert(!v.v[1] && !v.v[3] && !v.v[5]);
  return v.v[0] + 13 * v.v[2] + 169 * v.v[4];
}
int index3(int u, int v) {
  int x = u % 13, y = u / 13 % 13, w = u / 169;
  int X = v % 13, Y = v / 13 % 13, W = v / 169;
  return (x * X + 2 * y * W + 2 * w * Y) % 13 +
         13 * ((x * Y + y * X + 2 * w * W) % 13) +
         169 * ((x * W + y * Y + w * X) % 13);
}
void setup() {
  cin >> z;
  for (int &i : eta)
    cin >> i;
  fill(logs, logs + 2197, -1);
  int e = 1;
  for (int i = 0; i < 61; i++) {
    assert(!i || e != 1);
    logs[e] = i;
    e = index3(e, z);
  }
  assert(e == 1);
  int digits[2197] = {};
  for (int i = 1; i < 2197; i++) {
    int v = 1;
    for (int j = 1; j <= 36; j++)
      v = index3(v, i);
    assert(logs[v] >= 0);
    digits[i] = logs[v];
  }
  copy(digits, digits + 2197, logs);
  for (int i = 0; i < 10; i++) {
    int v = 1;
    for (int j = 0; j < 4; j++) {
      coeff[i][j][0] = v % 13;
      coeff[i][j][1] = v / 13 % 13;
      coeff[i][j][2] = v / 169;
      v = index3(v, eta[i]);
    }
  }
  int n, m;
  cin >> n >> m;
  for (int j = 0; j < n + m; j++) {
    Sig x;
    for (int &i : x)
      cin >> i;
    assert(count(x.begin(), x.end(), -1) <= 1);
    for (int i = 0; i < (count(x.begin(), x.end(), -1) ? 61 : 1); i++) {
      U h = 0;
      for (int k = 0; k < 10; k++) {
        h = h * 61 + (x[k] < 0 ? i : x[k]);
        if (k == 0)
          first[h] = true;
        if (k == 1)
          second[h] = true;
        if (k == 2)
          third[h] = true;
      }
      (j < n ? bad : control).insert(h);
    }
  }
  assert(cin && n > 0 && m > 0);
  cout << J << " expanded targets " << bad.size() << " controls "
       << control.size() << endl;
}
int digit(const F h[4], int i) {
  if constexpr (J == 6) {
    // Multiply the six conjugates of h at a fixed evaluation point.
    F e = embed(eta[i]), v = 1;
    for (int k = 0; k < 6; k++) {
      F y = h[3].sigma(k);
      for (int j = 2; j >= 0; j--)
        y = y * e + h[j].sigma(k);
      v = v * y;
    }
    int r = index6(v);
    assert(r);
    return logs[r];
  } else {
    F b[3];
    for (int l = 0; l < 3; l++) {
      V s = {};
      for (int j = 0; j < 4; j++)
        s += h[j].v * uint16_t(coeff[i][j][l]);
      b[l] = F(s % uint16_t(13));
    }
    int r = Cubic{b[0], b[1], b[2]}.norm().index();
    assert(r);
    return logs[r];
  }
}
long long tested = 0;
void test(F s, F b, F c) {
  ++tested;
  F sb = s * b, w = sb * c, u = sq(c), v = cube(s) * c + cube(b);
  F h[4] = {sq(sb) - v.scale(2) + w.scale(4) - u, v - w.scale(5) + u.scale(3),
            w - u.scale(3), u};
  U key = 0;
  for (int i = 0; i < 10; i++) {
    key = key * 61 + digit(h, i);
    if ((i == 0 && !first[key]) || (i == 1 && !second[key]) ||
        (i == 2 && !third[key]))
      return;
  }
  assert(!bad.count(key));
  control.erase(key);
}

constexpr U E = J == 5 ? 24347 : J == 6 ? 64859 : J == 7 ? 57605195 : 53490539;
constexpr U M = J == 5   ? 2074736989ULL
                : J == 6 ? 7638718016161ULL
                : J == 7 ? 30686352325984ULL
                         : 6258957632346646ULL;
static_assert((61 * E + 1) % ((Q - 1) / (J == 6 ? 61 : 1)) == 0);
static_assert((61 * M) % (N / (J == 6 ? 1 : 61)) == 1);

void pairs() {
  // Write x+y=S, xy=t*S^2 with third coordinate -1.
  // The 61st Newton sum divided by S^61 is the polynomial H(t).
  int h[62][31] = {};
  h[0][0] = 2;
  h[1][0] = 1;
  for (int n = 2; n <= 61; n++)
    for (int i = 0; i <= 30; i++)
      h[n][i] = (h[n - 1][i] + 13 - (i ? h[n - 2][i - 1] : 0)) % 13;
  F unit = J == 6 ? embed(z) : F(1);
  vector<bool> seen(Q);
  int reps = 0;
  for (int k = 1; k < Q; k++) {
    if (seen[k])
      continue;
    F t = F::read(k);
    for (int j = 0; j < J; j++)
      seen[t.sigma(j).code()] = true;
    ++reps;
    F b[7];
    b[0] = 1;
    b[1] = t;
    for (int i = 2; i <= 6; i++)
      b[i] = b[i - 1] * t;
    F v = 0;
    for (int i = 5; i >= 0; i--) {
      V sum = {};
      for (int j = 0; j < 6 && 6 * i + j <= 30; j++)
        sum += b[j].v * uint16_t(h[61][6 * i + j]);
      v = v * b[6] + F(sum % uint16_t(13));
    }
    if (v == F(0))
      continue;
    F s = v.pow(E);
    if constexpr (J == 6)
      if (!(s.pow(61) * v == F(1)))
        continue;
    for (int i = 0; i < (J == 6 ? 61 : 1); i++) {
      F n = t * sq(s);
      test(s - 1, n - s, -n);
      if constexpr (J == 6)
        s = s * unit;
    }
    if (reps % 5000000 == 0)
      cout << "pair parameters " << reps << endl;
  }
  cout << "pair representatives " << reps << " tested " << tested << endl;
}
void triples() {
  // X^61 has trace zero in the cubic extension. Parameterize that
  // projective line by theta + t theta^2, together with theta^2.
  vector<bool> seen(Q);
  F w = d.pow((Q - 1) / 3), h = d.pow(4);
  Cubic unit = base(z);
  int reps = 0;
  for (int k = 0; k <= Q; k++) {
    if (k < Q && seen[k])
      continue;
    Cubic y{0, 0, 1};
    if (k < Q) {
      F t = F::read(k);
      y = Cubic{0, 1, t};
      for (int i = 0; i < J; i++) {
        F a = t;
        for (int l = 0; l < 3; l++) {
          seen[a.code()] = true;
          a = a * w;
        }
        t = t.sigma() * h;
      }
    }
    ++reps;
    if constexpr (J != 6) {
      int val = y.norm().index();
      assert(val);
      if (logs[val] != 0)
        continue;
    }
    Cubic x = y.pow(M);
    for (int i = 0; i < (J == 6 ? 1 : 61); i++) {
      auto [a, b, c] = x;
      F s = a.scale(3), B = (sq(a) - d * b * c).scale(3);
      F C = cube(a) + d * cube(b) + sq(d) * cube(c) - (d * a * b * c).scale(3);
      test(s, B, C);
      if constexpr (J != 6)
        x = x * unit;
    }
  }
  cout << "cubic representatives " << reps << " total tested " << tested
       << endl;
}
int main() {
  init();
  setup();
  pairs();
  triples();
  cout << "unrecovered controls " << control.size() << endl;
  assert(control.empty());
}
