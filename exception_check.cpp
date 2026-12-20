// g++ -O3 -std=c++17 exception_check.cpp -o check && ./check
// Full span, X ends (2,1), both permissible short-end cases, 5 <= p < 100.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
using namespace std;
using Four=array<int,4>;
int p,M,m,n,c,d,L,S,f,branch;
int Y[101], w[4], flip[4]={0,2,1,3}, sizeMask[4]={0,1,1,2};
Four mask[101];
long long nodes,roots,leaves;
int weight(int b,int i) {return (b&1)*Y[i]+(b>>1)*Y[L-i];}
int findMask(int z){for(int b=0;b<4;b++)if(w[b]==z)return b;return -1;}
// r<0 until the first pair whose sum is below three.
void visit(int i,int missingY,int missingX,int vLeft,int hLeft,int r) {
    nodes++;
    if(i>M){assert(!missingX&&!missingY&&!vLeft&&!hLeft);leaves++;return;}
    Four old{};
    for(int j=max(1,i-L);j<i;j++)
        for(int k=0;k<4;k++)old[k]+=weight(mask[j][k],i-j);
    for(int x=0;x<=2;x++) for(int y=0;y<=2;y++){
        if(x+y==0||x+y>3||(i==M&&(x!=1||y!=1)))continue;
        int nextR=(r<0 && x+y<3)?i:r;
        if(nextR<0 && i>=c)continue;
        int rx=missingX-x-(i<M?y:0);
        if(rx<0 || rx>3*(M-i) || rx<M-i)continue;
        int v=p-n*x-(m-n)*y-old[0], z=p-n*y-(m-n)*x-old[1];
        int h=p-f*x-(n-f)*y-old[2], b=p-f*y-(n-f)*x-old[3];
        int left=findMask(v);
        if(left<0)continue;
        for(int right=0;right<4;right++){
            int u=z-w[right],top=findMask(h-u);
            if(top<0 || u<0)continue;
            for(int bottom=0;bottom<4;bottom++){
                int a=b-(branch-2)*u-w[bottom];
                if(a<0)continue;
                int ry=missingY;
                if(i>L){if(u||a)continue;}
                else if(2*i>L){if(Y[i]!=u||Y[L-i]!=a)continue;}
                else {
                    if(2*i==L && u!=a)continue;
                    Y[i]=u;Y[L-i]=a;ry-=u+(2*i<L?a:0);
                }
                if(ry<0 || (2*i+1>=L && ry))continue;
                mask[i]={left,right,top,bottom};
                if(2*i>=S){
                    bool match=true;
                    for(int k=0;k<4;k++)if(mask[i][k]!=flip[mask[S-i][k^1]])match=false;
                    if(!match)continue;
                }
                int vv=vLeft,hh=hLeft;
                if(2*i<=S){
                    vv-=sizeMask[left]+(2*i<S?sizeMask[right]:0);
                    hh-=sizeMask[top]+(2*i<S?sizeMask[bottom]:0);
                }
                if(vv<0||hh<0)continue;
                visit(i+1,ry,rx,vv,hh,nextR);
            }
        }
    }
}
int main(){
    for(p=5;p<100;p+=2){
        bool prime=true;
        for(int j=3;j*j<=p;j+=2)if(p%j==0)prime=false;
        if(!prime)continue;
        M=p/2;roots=nodes=leaves=0;
        for(n=1;n<=M;n++){
            m=p-n;c=3*n-p;f=m-c;
            if(c<=0||c>20||f<0||f>n)continue;
            for(branch=2;branch<=3;branch++){
                d=p-branch*c;if(d<=0||d==c)continue;
                w[0]=0;w[1]=c;w[2]=d;w[3]=c+d;
                mask[0]={0,1,1,branch};
                for(L=2;L<=M;L++){
                    S=p-1-L;Y[0]=c;Y[L]=d;
                    roots++;visit(1,p-c-d,p-3,n-1,m-1-sizeMask[branch],-1);
                }
            }
        }
        cout<<p<<" "<<roots<<" "<<nodes<<" "<<leaves<<endl;
        if(leaves)return 1;
    }
}
