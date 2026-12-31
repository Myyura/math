// Independent implementation of the sufficient budget tests in Sections 5 and 6.
#include <algorithm>
#include <iostream>
#include <set>
#include <tuple>
using namespace std;

constexpr int first_order = 16, last_order = 69;
constexpr int glue_limit = 2;

bool screen(int N, int x, int w, int y, int d, int G) {
    const int m = N <= 4 ? N - (d > 0) :
                  w > 0  ? (d ? 3 : 6) : (d ? N-1 : N+1);
    const int units = 3*x + w + y - d - (N == 2);
    if (units < 0) return true; // Inadmissible tuple.

    auto try_apex = [&](int f, int t) {
        for (int q = 0; q <= glue_limit && 5*q+f <= y && 4*q <= units; ++q) {
            const int V = units - 4*q, J = y - f - 5*q, K = G - t;
            if (V < 2*x || (q > 0 && V+4 <= 3*m)) break;
            const int P = max(0, (V-m+1)/2), e = max(0, m-x);
            // Test (I) with additional pairs of fours.
            const int r = min(w/2, V/2-x);
            if (V-x-min(x+r,P) + (w>2*r) + (!x && !r && J%6) <= K+J/6) return true;
            // Test (II) with individual fours.
            if (x <= P && max({2*e,V-2*x-w+e,m-1}) + (J%6!=0)
                          + (V<w+2*x+m) <= K+J/6) return true;
            // Cover every long edge with a cubic pair.
            if (x >= m && V+1 >= 2*x+w+m) {
                const int l = min(J, (V+1-2*x-w-m)/2);
                if (V-2*x-w-l + ((J-l)%6!=0) <= K+(J-l)/6) return true;
            }
        }
        return false;
    };
    for (int s = 0; s <= min(d,y/6); ++s)
        if (try_apex(6*s,2*(d-s))) return true;
    return d >= 3 && d-1 <= y && try_apex(d-1,4);
}

int main() {
    set<tuple<int,int,int,int>> fail;
    for (int N = 2; N <= last_order; ++N)
    for (int y = 0; N+2*y <= last_order; ++y)
    for (int x = 0; N+2*x+2*y <= last_order && (N!=2 || x<=y+1); ++x)
    for (int d = 0; d <= max(0,y-x+(N==2)); ++d)
    for (int w = 0; w <= last_order-N-2*y-2*x; ++w) {
        const int base = N+2*x+2*y;
        const int last = N <= 4 ? w : last_order-base;
        for (int b = max({w,first_order-base,6-N-2*y}); b <= last; ++b) {
            // The budget increases with b. All other inputs stay fixed.
            if (screen(N,x,w,y,d,(base+b-6)/2)) break;
            fail.emplace(N,x,b,y);
        }
    }
    for (auto [N,x,b,y] : fail) cout << N << " " << x << " " << b << " " << y << "\n";
}
